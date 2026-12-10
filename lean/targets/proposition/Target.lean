import Mathlib

open Polynomial

/-- The quadratic multiplier in the binary polynomial recurrence. -/
noncomputable def GallardoRahavandrainyLengthBoundTarget.M : (ZMod 2)[X] :=
  X ^ 2 + X + 1

/-- Remove all factors at the roots 0 and 1. Over ZMod 2, X - 1 = X + 1. -/
noncomputable def GallardoRahavandrainyLengthBoundTarget.oddPart
    (S : (ZMod 2)[X]) : (ZMod 2)[X] :=
  S /ₘ (X ^ S.rootMultiplicity 0 * (X - C 1) ^ S.rootMultiplicity 1)

/-- The source term A_(2k+1) at index k of the odd subsequence. -/
noncomputable def GallardoRahavandrainyLengthBoundTarget.oddSeq
    (A : (ZMod 2)[X]) : ℕ → (ZMod 2)[X]
  | 0 => GallardoRahavandrainyLengthBoundTarget.oddPart A
  | k + 1 => GallardoRahavandrainyLengthBoundTarget.oddPart
      (1 + GallardoRahavandrainyLengthBoundTarget.M *
        GallardoRahavandrainyLengthBoundTarget.oddSeq A k)

/-- The source term A_(2k), with A_0 equal to the starting polynomial. -/
noncomputable def GallardoRahavandrainyLengthBoundTarget.evenTerm
    (A : (ZMod 2)[X]) (k : ℕ) : (ZMod 2)[X] :=
  if k = 0 then A else
    1 + GallardoRahavandrainyLengthBoundTarget.M *
      GallardoRahavandrainyLengthBoundTarget.oddSeq A (k - 1)

/-- One plus the least positive index from which the terminal pair persists. -/
noncomputable def GallardoRahavandrainyLengthBoundTarget.rA (A : (ZMod 2)[X]) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ k, m ≤ k →
    GallardoRahavandrainyLengthBoundTarget.evenTerm A k = X * (X + 1) ∧
    GallardoRahavandrainyLengthBoundTarget.oddSeq A k = 1} + 1

/-- The uniform polynomial bound predicted in §1 of arXiv:2510.07530v1. -/
def wishpool_target_prop : Prop :=
  ∃ p : ℕ[X], ∀ A : (ZMod 2)[X], A ≠ 0 →
    GallardoRahavandrainyLengthBoundTarget.rA A ≤ p.eval A.natDegree
