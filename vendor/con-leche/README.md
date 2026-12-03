# Pinned ConLeche set-theory subset

This directory contains the exact mathematical source closure needed by Jech Chapter 1 from official ConLeche commit `f619b39396be03e2a51ee96aa9ff20f9df6f3b78`. `UPSTREAM.json` lists each unchanged file, its size and SHA-256. Every listed file was compared byte-for-byte with the downloaded pinned Git checkout before packaging. The original Apache 2.0 license is retained.

`lakefile.lean`, `lean-toolchain`, this README, and `ConLeche/SetTheory.lean` are locally authored packaging metadata/umbrella. They make the unchanged source subset independently buildable; they are not a replacement or fork of the SetTheory axioms. The rest of the ConLeche checker is irrelevant to this chapter and is not included. No upstream mathematical file is modified.

Repository: https://github.com/leanprover/con-leche

The Lean 4.36.0 installation supplies its ordinary core/standard library. No mathlib or network dependency fetch is required to build this package after that compiler is available.
