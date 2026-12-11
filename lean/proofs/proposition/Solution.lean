-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Mathlib
import Target
import D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound

/-!
trureturing proves `result : claim` in `D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound` at
the pinned commit: a polynomial in the degree bounds `r_A` for every nonzero `A`. The upstream `M`,
`oddPart` and `oddSeq` (from `GallardoRahavandrainyBinaryCollatz`) and `evenTerm`, `rA` have the same
equations as the topic's definitions. The two recursive odd sequences are identified by induction on
the index through their equation lemmas; then the even terms and `rA` agree, and the upstream
polynomial witnesses the topic's proposition.
-/

theorem LengthBoundBridge.M_eq :
    GallardoRahavandrainyLengthBoundTarget.M =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.M := by
  first
  | rfl
  | (unfold GallardoRahavandrainyLengthBoundTarget.M
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.M
     ring)

theorem LengthBoundBridge.oddPart_eq (S : Polynomial (ZMod 2)) :
    GallardoRahavandrainyLengthBoundTarget.oddPart S =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddPart S := by
  first
  | rfl
  | (unfold GallardoRahavandrainyLengthBoundTarget.oddPart
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddPart
     congr!)

theorem LengthBoundBridge.oddSeq_eq (A : Polynomial (ZMod 2)) (k : ℕ) :
    GallardoRahavandrainyLengthBoundTarget.oddSeq A k =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq A k := by
  induction k with
  | zero =>
    first
    | rfl
    | simp only [GallardoRahavandrainyLengthBoundTarget.oddSeq,
        D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq, LengthBoundBridge.oddPart_eq]
  | succ k ih =>
    simp only [GallardoRahavandrainyLengthBoundTarget.oddSeq,
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq, ih, LengthBoundBridge.M_eq,
      LengthBoundBridge.oddPart_eq]
    try rfl

theorem LengthBoundBridge.evenTerm_eq (A : Polynomial (ZMod 2)) (k : ℕ) :
    GallardoRahavandrainyLengthBoundTarget.evenTerm A k =
      D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound.evenTerm A k := by
  simp only [GallardoRahavandrainyLengthBoundTarget.evenTerm,
    D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound.evenTerm, LengthBoundBridge.oddSeq_eq,
    LengthBoundBridge.M_eq]
  try rfl

theorem LengthBoundBridge.rA_eq (A : Polynomial (ZMod 2)) :
    GallardoRahavandrainyLengthBoundTarget.rA A =
      D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound.rA A := by
  simp only [GallardoRahavandrainyLengthBoundTarget.rA,
    D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound.rA, LengthBoundBridge.evenTerm_eq,
    LengthBoundBridge.oddSeq_eq]
  try rfl

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨p, hp⟩ := D5.S1.Recurrence.GallardoRahavandrainyCollatzLengthBound.result
  refine ⟨p, fun A hA => ?_⟩
  rw [LengthBoundBridge.rA_eq]
  exact hp A hA
