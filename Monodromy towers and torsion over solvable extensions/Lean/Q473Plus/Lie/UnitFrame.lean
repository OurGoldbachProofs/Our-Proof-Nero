import Q473Plus.Lie.MatrixIndependent
import Q473Plus.Lie.ColumnBasis
import Q473Plus.Lie.ColumnFrame
namespace Q473Plus.Lie.Nearby
variable {V F I J : Type} [CommRing V] [IsDomain V] [IsPrincipalIdealRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]
    [Fintype J] {d : J → ℕ}

theorem unit_frame (Z : Submodule V (I → F)) (fg : Z.FG)
    (full : ∀ i, Pi.single i (1 : F) ∈ Z)
    (E : ∀ i, Fin (d i) → Fin (d i) → Module.End F (I → F))
    (z : ∀ i, Fin (d i))
    (mul : ∀ i a b c, E i a b * E i b c = E i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, E i a b * E j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → E i a b * E i c e = 0)
    (diag : (∑ i, ∑ a, E i a a) = 1)
    (stable : ∀ i a b x, x ∈ Z → E i a b x ∈ Z) :
    ∃ (m : J → ℕ) (B : ∀ i, Fin (m i) → I → F)
      (e : (Σ i, Fin (m i) × Fin (d i)) ≃ I) (P Q : Matrix I I F),
      Q * P = 1 ∧ P * Q = 1 ∧
      Z = Submodule.span V (Set.range (fun j => fun i => Q i j)) ∧
      ∀ j k a i, Q i (e ⟨j,k,a⟩) = E j a (z j) (B j k) i := by
  let A := fun i a b => (E i a b).restrictScalars V
  have col := fun i => column_basis (Z.map (A i (z i) (z i))) (fg.map _)
  choose m B li basis using col
  have fix : ∀ i k, E i (z i) (z i) (B i k) = B i k := by
    intro i k
    have mem : B i k ∈ Z.map (A i (z i) (z i)) := by
      rw [basis]
      exact Submodule.subset_span (Set.mem_range_self k)
    obtain ⟨x,_,hx⟩ := mem
    rw [← hx]
    exact congrArg (fun f : Module.End F (I → F) => f x) (mul i (z i) (z i) (z i))
  have diag' : (∑ i, ∑ a, A i a a) = 1 := by
    apply LinearMap.ext
    intro x
    simpa only [A,LinearMap.sum_apply,LinearMap.restrictScalars_apply,Module.End.one_apply]
      using congrArg (fun f : Module.End F (I → F) => f x) diag
  have span := matrix_units_span Z A z B (fun i a b c =>
    congrArg (fun f : Module.End F (I → F) => f.restrictScalars V) (mul i a b c))
    diag' stable basis
  have indep := matrix_units_independent E z B mul off cross fix li
  obtain ⟨e,P,Q,hq,hp,sp,he⟩ := column_frame Z _ span indep full
  exact ⟨m,B,e,P,Q,hq,hp,sp,fun j k a i => he ⟨j,k,a⟩ i⟩
end Q473Plus.Lie.Nearby
