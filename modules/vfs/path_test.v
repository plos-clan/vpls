module vfs

fn test_local_uris_have_the_same_paths_on_every_host() {
	paths := {
		'file:///a//b/../c':              '/a/c'
		'file:///a/.hidden/d.e-f_~':      '/a/.hidden/d.e-f_~'
		'file:///tmp/a%20b':              '/tmp/a b'
		'FiLe://LOCALHOST/tmp/%E4%B8%AD': '/tmp/中'
		'file:///tmp/a%23b%25':           '/tmp/a#b%'
		'file:///C:':                     '/C:/'
		'file:///c%3A':                   '/c:/'
		'file:///C:/':                    '/C:/'
		'file:///c%3A/a%20b':             '/c:/a b'
		'file:////D:/../.':               '/D:/'
		'file:///D:/a/../../b':           '/D:/b'
	}
	for uri, expected in paths {
		path := Path.from_uri(uri)!
		assert path == expected
		assert Path.from_uri(path.uri()!)! == path
	}
	assert Path('/C:/main.v').dir() == '/C:/'
	assert Path('/C:/').dir() == ''
	assert Path('/src').dir() == '/'
	assert Path('/').dir() == ''
}

fn test_file_uris_reject_ambiguous_locations() {
	invalid := [
		'untitled:workspace',
		'https://host/project',
		'file://remote/project',
		'file://name@localhost/tmp',
		'file:relative',
		'file:///tmp/%00',
		'file:///tmp/%zz',
		'file:///tmp?query=1',
		'file:///tmp#fragment',
	]
	for uri in invalid {
		Path.from_uri(uri) or { continue }
		assert false, uri
	}
}

fn test_paths_distinguish_relative_and_rooted_references() {
	base := Path('/C:/App')
	drive := Path.from_manifest(r'D:\Lib\Sub')
	assert base.anchor(drive)! == '/D:/Lib/Sub'
	assert base.anchor(Path.from_manifest(r'\Lib'))! == '/C:/Lib'
	assert base.anchor('D:/Lib')! == '/D:/Lib'
	assert base.anchor('/D:/Lib')! == '/D:/Lib'
	assert base.anchor('Lib')! == '/C:/App/Lib'
	for invalid in ['D:Lib', r'\\remote\share', 'D:'] {
		base.anchor(Path.from_manifest(invalid)) or { continue }
		assert false, invalid
	}
}
