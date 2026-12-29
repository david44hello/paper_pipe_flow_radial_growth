# Radial Velocity in Linearized Pipe Flow Can Grow by the Cube Root of the Reynolds Number at Prescribed Times

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/WGDCS.SSWPH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25672146  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25672145

## Abstract

We study small disturbances of laminar flow in a circular pipe with no-slip walls at high Reynolds number Re. For every fixed nonzero axial frequency and every fixed a > 0 we construct axisymmetric initial disturbances without swirl, of unit L² norm, for which the radial velocity of the linearized flow has L² norm at least c Re^(1/3) at time a Re^(1/3), for all sufficiently large Re and with c > 0 independent of Re. This disproves the bound on the radial velocity, uniform in the Reynolds number, that we conjectured in an earlier paper. The bound conjectured there for the full velocity remains open. For each axial frequency k we test ik times the azimuthal vorticity amplitude against a fixed smooth function supported away from the axis and the wall. We compute the leading term of the operator norm of this observation, and for oscillatory initial data we expand it to arbitrary order. The estimates are uniform on compact sets of nonzero axial frequencies and give examples of finite energy in an infinite pipe. The growth comes from the classical Orr mechanism, in which the shear undoes an initial tilt of the disturbance. The proof tests the vorticity equation in the interior of the pipe against localized solutions of the adjoint problem, and it needs no boundary condition for the vorticity. For comparison, we give a short proof that, by the classical lift-up effect, solutions of the full nonlinear equations that do not depend on the axial variable can make an excursion of fixed L² size from smooth data of size C/Re and then decay.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_pipe_flow_radial_growth/tree/main/lean (checked with `lake comparator` and `nanoda`).

All eight numbered statements of version 1 of the paper (Theorem 1.1, Corollary 1.2, Lemma 2.1, and Proposition 4.1) are proved in Lean 4 from explicit typed PDE evolution interfaces in `lean/PipeRadialGrowth/Defs/Core.lean`, including short modal and energy-cancellation steps of this paper's own proof, with no `sorry` and no custom axioms. Theorem 1.1 and Lemma 2.1 are proved over smooth compactly supported radial core data `C^∞_c(0, 1)` with real cutoff `ζ` (the completion extension to all `u(0) ∈ H_k` is not separately formalized here), and Corollary 1.2 and Proposition 4.1 take the typed evolution structures (`ModalLinearFlow`, `PipeLinearEvolution`, `AxiallyIndependentNSSystem`, and `IsGlobalStrongAxIndepPertNS`) as explicit hypotheses; these typed inputs are assumed as hypotheses and are not proved in this repository.

See [lean/README.md](lean/README.md) for the statement summary, full list of typed hypotheses and scope notes, and verification instructions (`./scripts/check.sh` and `lake comparator --config comparator.json`), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for the reading guide, and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) for the claim-by-claim map.

## Contents

- `paper/pipe_radial_growth_v1.pdf`: the paper (v1, 6 pages).
- `paper/pipe_radial_growth_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of Theorem 1.1, Corollary 1.2, Lemma 2.1, and Proposition 4.1 (v1, parameterized by typed PDE evolution interfaces).
- `LICENSE`, `NOTICE`, and `licenses/Apache-2.0.txt`: copyright and third-party license notices.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic timestamp proofs (`v1/` for the paper, `lean_v1/` for the Lean 4 formalization).

## License

- The paper (`paper/`) and our own Lean 4 sources and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
- Third-party Lean source (`lean/PipeRadialGrowth/External/FourierPlancherelL1L2.lean`) retains its Apache License 2.0 terms; see [NOTICE](NOTICE) and [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 01:15:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981768** (`2026-12-27 01:22:09 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pipe_flow_radial_growth/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: Lean 4 formalization in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 16:48:51 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
