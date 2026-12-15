module sequence

@[inline]
pub fn partition_point[T, K](values []T, key K, before fn (T, K) bool) int {
	mut start, mut end := 0, values.len
	for start < end {
		middle := start + (end - start) / 2
		value := values[middle]
		if before(value, key) {
			start = middle + 1
			continue
		}
		end = middle
	}
	return start
}

pub fn sort_unique[T](mut values []T) {
	for slot in 1 .. values.len {
		if values[slot - 1] < values[slot] { continue }
		values.sort()
		deduplicate(mut values)
		return
	}
}

pub fn deduplicate[T](mut values []T) {
	mut end := 0
	for slot, value in values {
		if end > 0 && value == values[end - 1] { continue }
		if end != slot { values[end] = value }
		end++
	}
	if end < values.len {
		values.delete_many(end, values.len - end)
	}
}

@[inline]
pub fn coalesce[T](mut parts []T, value T) {
	mut next := value
	for parts.len > 0 {
		next = parts.last().join(next) or { break }
		parts.delete_last()
	}
	parts << next
}

pub type SortedStrings = []string

pub fn (mut keys SortedStrings) load_keys[V](entries map[string]V) {
	if keys.len > 0 || entries.len == 0 { return }
	keys = SortedStrings{ cap: entries.len }
	for name, _ in entries { keys << name }
	keys.sort()
}

fn (values SortedStrings) lower_bound(key string) int {
	before := fn (word string, start string) bool { return word < start }
	return partition_point(values, key, before)
}

pub fn (values SortedStrings) includes(value string) bool {
	slot := values.lower_bound(value)
	return slot < values.len && values[slot] == value
}

pub fn (values SortedStrings) prefixed(prefix string) []string {
	if prefix == '' { return values }
	tail := values[values.lower_bound(prefix)..]
	end := partition_point(tail, prefix,
		fn (name string, key string) bool { return name.starts_with(key) })
	return tail[..end]
}
