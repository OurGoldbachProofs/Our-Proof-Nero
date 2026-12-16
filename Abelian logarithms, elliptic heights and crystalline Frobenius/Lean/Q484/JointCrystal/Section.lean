import Q484.JointCrystal.SectionRow
import Q484.JointCrystal.PureSystem

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping
open scoped Classical

variable {ι κ : Type} [Fintype (Col ι κ)] {k : ℕ}

theorem markSection (F : Set (FrameWord ι κ k → ℤ)) (b : ℕ)
    (hb : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^b) :
    ∃ R : FrameTensor ι κ k →L[ℂ] FrameTensor ι κ k,
      ‖R‖ ≤ sectionCost (Fintype.card (FrameWord ι κ k)) b ∧
      ∀ x ∈ equationSpace ℂ F, R (projectMarks ι κ k x) ∈ equationSpace ℂ F ∧
        projectMarks ι κ k (R (projectMarks ι κ k x)) = projectMarks ι κ k x := by
  let T := Set.range (fun l => pureSystem F l)
  obtain ⟨n,f,hf,hli,hspan⟩ := rowBasis T
  have hsize : ∀ i a, (f i a).natAbs ≤ 2^b := by
    intro i a
    obtain ⟨l,hl⟩ := hf i
    rw [← hl]
    exact pureSystem_size F b hb l a
  obtain ⟨L,hL,hn⟩ := rowSection f hli hsize
  have rhs (i : Fin n) : ∃ g : FrameTensor ι κ k →ₗ[ℂ] ℂ,
      (∀ x, ‖g x‖ ≤ ‖x‖) ∧ ∀ x ∈ equationSpace ℂ F,
        g (projectMarks ι κ k x) = integralForm ℂ (f i) x := by
    obtain ⟨l,hl⟩ := hf i
    rw [← hl]
    rcases l with u | w
    · refine ⟨0, fun x => by simp, ?_⟩
      intro x hx
      exact ((equationSpace_iff ℂ F x).mp hx u.val u.property).symm
    · refine ⟨LinearMap.proj w.val, fun x => norm_le_pi_norm x w.val, ?_⟩
      intro x hx
      change (if pureWord w.val then (0 : ℂ) else x w.val) = _
      simp [w.property, integralForm_apply, pureSystem, ite_mul]
  choose g hg he using rhs
  let G := LinearMap.pi g
  let R := (L.comp G).toContinuousLinearMap
  have hc : 0 ≤ sectionCost (Fintype.card (FrameWord ι κ k)) b := by
    unfold sectionCost
    positivity
  refine ⟨R, R.opNorm_le_bound hc ?_, ?_⟩
  · intro x
    refine (hn (G x)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => hg i x)
  intro x hx
  let y := R (projectMarks ι κ k x)
  have hxy : y - x ∈ equationSpace ℂ T := by
    apply (rowBasis_equationSpace hspan _).mpr
    intro i
    rw [map_sub, sub_eq_zero]
    exact (congrFun (hL (G (projectMarks ι κ k x))) i).trans (he i x hx)
  have hboth : y - x ∈ equationSpace ℂ F ⊓ pureSpace ℂ ι κ k := by
    apply (pureSystem_eq ℂ F _).mpr
    intro l
    exact (equationSpace_iff ℂ T _).mp hxy _ (Set.mem_range_self l)
  rw [Submodule.mem_inf, ← ker_projectMarks, LinearMap.mem_ker, map_sub, sub_eq_zero] at hboth
  refine ⟨?_, hboth.2⟩
  change y ∈ equationSpace ℂ F
  simpa using (equationSpace ℂ F).add_mem hboth.1 hx

end Q484.JointCrystal
