# Dependencies and reuse

The Lean project uses [VCVio](https://github.com/Verified-zkEVM/VCVio) for probabilistic oracle computations and [riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm) for RISC-V register, arithmetic, memory, and decoding definitions. Their versions and transitive dependencies are pinned in `lake-manifest.json`; their licenses remain in the dependency repositories.

The RISC-V model adds its own memory checks, the missing RV64 word operations, syscall decoding, and hash pricing on top of the imported decoder and instruction semantics. The imported executable decoder is not formally related to the upstream Sail decoder; the regression tests do not establish full ISA conformance.

The [SPHINCS proof](https://github.com/leanEthereum/leanMultisig/tree/main/formal/sphincs) was first modified for sig.golf and has since been further modified for this project.
