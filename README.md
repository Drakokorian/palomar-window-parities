# Optimal window parities for binary reconstruction from unordered end counts

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12548v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

The proof classifies integer tests whose window parities recover a binary word up to reversal from its unordered end counts.

## What the proof covers

For a fixed deck, the selected offsets suffice for decoding and every separating bounded label requires at least that many bits. The cost counts selected indices. The formal result covers binary words and ignores path entries beyond the specified length.

- `WindowBits.classification` — Classification of universal tests
- `WindowBits.word_recovery` — Recovery up to reversal
- `WindowBits.minimum_bits` — Minimum bit count
- `WindowBits.decode_correct` — Decoder correctness

## Proof outline

The proof pairs reflected windows, uses the first asymmetric interval as an anchor, and reconstructs the remaining orientations. A family of distinct orientations gives the lower bound.

## Sources and earlier work

- [Reconstruction of a Single String from a Part of its Composition Multiset](https://arxiv.org/abs/2208.14963v2). Z. Ye and O. Elishco studied ambiguity of reconstruction from these compositions.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12548v1). The original Lean 4.35.0 development was packaged as a Lean 4.37.1 module using only Init.

## Reproduction

Lean 4.37.1 with its standard library. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint credits AI with developing the result, proof and Lean formalization under human direction and assisting with writing and verification. It does not identify a model version. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
