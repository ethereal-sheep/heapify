# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.3.0] - 2026-02-01

### Changed

- `_with` functions and `PredHeapIterator` now accept generic `FnMut` functors instead of function pointers.

### Fixed

- Panic when heapifying empty or single-element slices.

## [0.2.0] - 2022-08-10

### Added

- `HeapIterator` and `PredHeapIterator` to iterate over a heap
- `make_heap_iter()` to construct a `HeapIterator`
- `make_heap_iter_with()` to construct a `PredHeapIterator` with a predicate
- `make_heap_with()`, `pop_heap_with()`, and `push_heap_with()` variants to operate on heap slices with a predicate
