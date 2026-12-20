module vfs

import net.urllib
import path as posix
import strings { equal_fold }

pub interface PathResolver {
	resolve_path(path Path) !Path
}

pub type Path = string

pub fn (path Path) uri() !string {
	if !path.starts_with('/') || path.contains_u8(0) {
		return error('expected an absolute path')
	}
	if Path.plain(path) { return 'file://' + path }
	url := urllib.URL{ path: path }
	return 'file://' + url.escaped_path()
}

fn Path.plain(path string) bool {
	mut slash := false
	for byte in path {
		if slash && byte in [`/`, `.`] { return false }
		slash = byte == `/`
		if slash || byte.is_alnum() { continue }
		if byte !in [`-`, `_`, `.`, `~`, `:`] { return false }
	}
	return !slash || path.len == 1
}

pub fn Path.has_scheme(uri string) bool {
	scheme := 'file:'
	if uri.len < scheme.len { return false }
	return equal_fold(uri.substr_unsafe(0, scheme.len), scheme)
}

pub fn Path.canonical(uri string, resolver PathResolver) !string {
	if !Path.has_scheme(uri) { return uri }
	path := Path.from_uri(uri)!
	return resolver.resolve_path(path)!.uri()
}

pub fn Path.from_uri(uri string) !Path {
	if uri.starts_with('file:///') {
		raw := uri.substr_unsafe(7, uri.len)
		if Path.plain(raw) { return Path.local(raw) }
	}
	url := urllib.parse(uri)!
	local := url.host == '' || equal_fold(url.host, 'localhost')
	user := url.user or { urllib.Userinfo{} }
	plain := url.raw_query == '' && url.fragment == '' && !url.force_query
	if user.username != '' || user.password_set {
		return error('workspace URI cannot contain credentials')
	}
	if url.scheme != 'file' || !local || !plain {
		return error('expected a local file workspace URI: ' + uri)
	}
	path := url.path
	if !path.starts_with('/') || path.contains_u8(0) {
		return error('expected an absolute workspace path')
	}
	return Path.local(Path.clean(path))
}

fn Path.local(path string) Path {
	if path.len == 3 && path[1].is_letter() && path[2] == `:` {
		return Path(path + '/')
	}
	return Path(path)
}

pub fn (path Path) root_len() int {
	if !path.starts_with('/') { return 0 }
	if path.len < 4 || !path[1].is_letter() { return 1 }
	if path[2] == `:` && path[3] == `/` { return 4 }
	return 1
}

pub fn Path.clean(raw string) Path {
	if raw == '' { return Path('.') }
	simple := !raw.ends_with('/') && !raw.starts_with('.')
	if simple && !raw.contains('//') && !raw.contains('/.') {
		return Path(raw)
	}
	mut path := Path(raw)
	if raw.starts_with('//') { path = Path('/' + raw.trim_left('/')) }
	root := path.root_len()
	if root <= 1 { return Path(posix.clean(path)) }
	drive := path.substr_unsafe(0, root - 1)
	tail := path.substr_unsafe(root - 1, path.len)
	return Path(drive + posix.clean(tail))
}

pub fn (root Path) encloses(path Path) bool {
	if !path.starts_with(root) { return false }
	if root.len == path.len { return true }
	return root.ends_with('/') || path[root.len] == `/`
}

pub fn (path Path) name() string {
	start := path.last_index_u8(`/`) + 1
	return path.substr_unsafe(start, path.len)
}

pub fn (path Path) dir() Path {
	if path in ['', '.'] { return Path('') }
	root := path.root_len()
	if path.len == root { return Path('') }
	cut := path.last_index_u8(`/`)
	if cut < 0 { return Path('.') }
	return Path(path[..int_max(cut, root)])
}

pub fn (base Path) join(child string) Path {
	if base == '' { return Path(child) }
	if child == '' { return base }
	if base.ends_with('/') { return Path(base + child) }
	return Path('${base}/${child}')
}

pub fn Path.from_manifest(raw string) Path {
	if !raw.contains_u8(`\\`) { return Path(raw) }
	return Path(raw.replace(r'\', '/'))
}

pub fn (base Path) relative(reference string) Path {
	if reference == '' { return base }
	child := Path.from_manifest(reference)
	return Path.clean(base.join(child))
}

pub fn (base Path) anchor(path Path) !Path {
	if path == '' { return base }
	if path.starts_with('//') { return error('expected a local path') }
	drive := path.len >= 2 && path[0].is_letter() && path[1] == `:`
	if drive && (path.len == 2 || path[2] != `/`) {
		return error('expected an absolute drive path')
	}
	if drive { return Path.clean('/' + path) }
	if !path.starts_with('/') { return Path.clean(base.join(path)) }
	if path.root_len() == 1 && base.root_len() > 1 {
		return Path.clean(base[..3] + path)
	}
	return Path.clean(path)
}

pub fn (path Path) rebase(parent Path, root Path) Path {
	if root == parent { return path }
	if parent == path { return root }
	if parent == '.' { return root.join(path) }
	mut offset := parent.len
	if parent.ends_with('/') { offset-- }
	if root.ends_with('/') { offset++ }
	tail := path.substr_unsafe(offset, path.len)
	return Path(root + tail)
}
