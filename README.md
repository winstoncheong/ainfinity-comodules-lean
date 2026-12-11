# Twisted complexes and A-infinity comodules in Lean 4

An agent-driven formalization project, directed and reviewed by
Winston Cheong, building on [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and Mathlib.

## Goal

Formalize, in Lean 4:

1. **Twisted complexes** — the groundwork machinery (absent from Lean
   as of December 2026).
2. **A-infinity comodules** — the definition layer and basic results
   from the work of Rina Anno, Sergey Arkhipov, and Timothy
   Logvinenko, in particular *A-infinity (co)algebras and (co)modules
   in monoidal DG categories* (arXiv:2303.11826) and the
   Anno–Logvinenko program on bar categories / derived
   module–comodule equivalence toward a DG Barr–Beck construction.

This is, in part, an homage to Winston's former advisor, Rina Anno,
under whom this material was his unfinished thesis project at Kansas
State.

## How the work is done

AI agents (OpenCode, on Winston Cheong's subscription) draft the
formalization in chunked, checkpointed passes; every statement is
kernel-checked, and human review is statement fidelity — does the
Lean say what the papers say. Tau Ceti's existing A-infinity tree
(algebras, modules, bimodules, bar constructions) is the foundation;
this repo adds the missing comodule / twisted-complex layer.

Status: just started, December 2026. Roadmap and survey notes in
`docs/`.
