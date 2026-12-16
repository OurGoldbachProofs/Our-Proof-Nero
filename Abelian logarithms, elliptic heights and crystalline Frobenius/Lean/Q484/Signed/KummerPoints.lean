import Q484.Signed.KummerDualBase

namespace Q484.Signed
open scoped TensorProduct
noncomputable section

variable (p : ℕ) [Fact p.Prime] (P : Type*) [AddCommGroup P] [Module.Finite ℤ P]

/-- Every map into the p-adic integers kills the torsion subgroup. -/
def kummerFreeDual :
    (P →ₗ[ℤ] ℤ_[p]) ≃+ (Fin (Module.finrank ℤ P) → ℤ_[p]) := by
  let N := Submodule.torsion ℤ P
  have hz : Module.rank ℤ N = 0 := by
    by_contra hn
    obtain ⟨f,hf⟩ := Module.one_le_rank_iff.mp (Cardinal.one_le_iff_ne_zero.mpr hn)
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R := ℤ) (f 1).val).mp (f 1).property
    have he : f ((c : ℤ) • (1 : ℤ)) = f 0 := by
      rw [map_smul, map_zero]
      exact Subtype.ext hc
    exact nonZeroDivisors.ne_zero c.property (by simpa using hf he)
  have hr : Module.finrank ℤ (P ⧸ N) = Module.finrank ℤ P := by
    have hn : Module.finrank ℤ N = 0 := by simp [Module.finrank,hz]
    simpa only [hn,add_zero] using N.finrank_quotient_add_finrank
  let b := (Module.finBasis ℤ (P ⧸ N)).reindex (finCongr hr)
  let F : (Fin (Module.finrank ℤ P) → ℤ_[p]) →+ (P →ₗ[ℤ] ℤ_[p]) :=
    { toFun := fun v => (b.constr ℤ v).comp N.mkQ
      map_zero' := by simp
      map_add' := by intro v w; rw [map_add]; rfl }
  refine (AddEquiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro v w hv
    funext i
    obtain ⟨x, hx⟩ := N.mkQ_surjective (b i)
    have he := DFunLike.congr_fun hv x
    change b.constr ℤ v (N.mkQ x) = b.constr ℤ w (N.mkQ x) at he
    simpa only [hx, Module.Basis.constr_basis] using he
  · intro h
    have hk : N ≤ LinearMap.ker h := by
      intro x hx
      obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff (R := ℤ) x).mp hx
      change (c : ℤ) • x = 0 at hc
      have he := congrArg h hc
      rw [map_smul, map_zero] at he
      exact (smul_eq_zero.mp he).resolve_left (nonZeroDivisors.ne_zero c.property)
    let y := N.liftQ h hk
    have he : b.constr ℤ (fun i => y (b i)) = y := by
      apply b.ext
      intro i
      simp
    refine ⟨fun i => y (b i), ?_⟩
    change (b.constr ℤ (fun i => y (b i))).comp N.mkQ = h
    rw [he]
    rfl

variable (C : Type*) [AddCommGroup C] [Module ℤ_[p] (KummerChar C)]
  (E : KummerChar C ≃+ (P →ₗ[ℤ] ℤ_[p]))

def kummerPointsIntegralBasisOfEquiv :
    Module.Basis (Fin (Module.finrank ℤ P)) ℤ_[p] (KummerChar C) := by
  let e := E.trans (kummerFreeDual p P)
  let u := LinearEquiv.ofBijective (padicAutomatic p e.toAddMonoidHom) e.bijective
  exact (Pi.basisFun ℤ_[p] (Fin (Module.finrank ℤ P))).map u.symm

def kummerPointsBasisOfEquiv :
    Module.Basis (Fin (Module.finrank ℤ P)) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C) :=
  (kummerPointsIntegralBasisOfEquiv p P C E).baseChange ℚ_[p]

end
end Q484.Signed

