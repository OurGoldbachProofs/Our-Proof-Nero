import Q473Plus.Effect.MIT04
import Q473Plus.Effect.BranchFields
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial IntermediateField

variable {k ι : Type} [Field k] [CharZero k] [IsAlgClosed k] [Fintype ι]

theorem count_chart (count : Count)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    (σ : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ (∅ : Set k)) K ≤ σ)
    (hn : Fintype.card ι ≤ σ)
    (S : Set (MvPolynomial ι k)) (deg : ∀ p ∈ S, p.totalDegree ≤ σ)
    (gt : ∀ (L : Type) [Field L] [Algebra k L] (ξ : ι → L),
      (∀ p ∈ S, aeval ξ p = 0) → GeneralType k (IntermediateField.adjoin k (Set.range ξ))) :
    {x : ι → k | (∀ p ∈ S, aeval x p = 0) ∧ ∀ i, x i ∈ K}.encard ≤
      (ack 23 (σ+1) : ℕ) := by
  let e := Fintype.equivFin ι
  let T := rename e '' S
  let X := {x : Fin (Fintype.card ι) → k | ∀ p ∈ T, eval x p = 0}
  have cut : CutOutInWeight σ X := by
    refine ⟨T,?_,rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (totalDegree_rename_le _ _).trans (deg p hp)
  have hc := count k σ _ hn ∅ (by simp; exact (algebraMap ℚ k).injective) K hk X cut
  have bound : (points (K : Set k) X).encard ≤ (ack 23 (σ+1) : ℕ) := by
    apply hc
    intro L _ _ ξ hv
    have hξ : ∀ p ∈ S, aeval (ξ ∘ e) p = 0 := by
      intro p hp
      have r : (aeval (R := k) ξ).comp (rename e) = aeval (ξ ∘ e) := by ext; simp
      rw [← r]
      exact hv (rename e p) fun x h => h _ ⟨p,hp,rfl⟩
    have h := gt L (ξ ∘ e) hξ
    rwa [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ] at h
  refine le_trans (Set.encard_le_encard_of_injOn (f := fun x : ι → k => x ∘ e.symm) ?_ ?_) bound
  · intro x hx
    refine ⟨?_,fun i => hx.2 _⟩
    rintro _ ⟨p,hp,rfl⟩
    have r : (aeval (R := k) (x ∘ e.symm)).comp (rename e) = aeval x := by ext; simp

    exact (DFunLike.congr_fun r p).trans (hx.1 p hp)
  · intro x _ y _ h
    funext i
    simpa using congrFun h (e i)

end Q473Plus.Effect.Atlas


