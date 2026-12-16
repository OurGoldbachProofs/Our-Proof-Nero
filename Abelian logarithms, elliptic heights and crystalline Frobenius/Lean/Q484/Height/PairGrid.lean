import Q484.Height.Heisenberg
import Q484.Height.Integrated

namespace Q484.Height
open Q484.Crystal
noncomputable section
variable {I : Type} [LinearOrder I]

def pairIndexEquiv (I : Type) [LinearOrder I] : PairIndex I ≃ Sym2 I :=
  Equiv.ofBijective (fun p : PairIndex I => s(p.val.1,p.val.2)) (by
    constructor
    · rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ h
      change s(i,j) = s(k,l) at h
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · have eq : i = j := le_antisymm hij hkl
        subst j
        rfl
    · intro z
      induction z using Sym2.inductionOn with
      | _ i j =>
        rcases le_total i j with h | h
        · exact ⟨⟨(i,j),h⟩,rfl⟩
        · refine ⟨⟨(j,i),h⟩,?_⟩
          change s(j,i) = s(i,j)
          simp only [Sym2.eq_iff]
          exact Or.inr ⟨trivial,trivial⟩)

variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
  [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem joint_of_pair_grids [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (q t : I → K) (g : PairIndex I → K) (h : Sym2 I → K)
    (a b : F) (ha : a ≠ 0)
    (formula : ∀ p : PairIndex I, algebraMap F K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap F K a * q p.val.2) -
      algebraMap F K b * (algebraMap F K a * q p.val.1) * (algebraMap F K a * q p.val.2))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (levels : HasMarkedGrids U (Sum.elim
      (fun p : I × Fin 2 => if p.2 = 0 then algebraMap F K a * q p.1 else t p.1) g)) :
    AlgebraicIndependent F (Sum.elim q h) := by
  have hm := marked_independent_of_grids F U _ levels
  let e := (pairIndexEquiv I).symm
  let f : (I ⊕ I) ⊕ Sym2 I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1)))
      (fun p => Sum.inr (e p))
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  apply unscale_joint q h a ha
  refine fine_joint _ t (g ∘ e) _ (fun z => (e z).val.1) (fun z => (e z).val.2) b ?_ ?_
  · intro z
    simpa only [e, Equiv.apply_symm_apply, Function.comp_apply] using formula (e z)
  · have he : Sum.elim
        (fun p : I × Fin 2 => if p.2 = 0 then algebraMap F K a * q p.1 else t p.1) g ∘ f =
        Sum.elim (Sum.elim (fun k => algebraMap F K a * q k) t) (g ∘ e) := by
      funext z
      rcases z with (k | k) | k <;> simp [f]
    rw [← he]
    exact hm.comp f hf

end
end Q484.Height
