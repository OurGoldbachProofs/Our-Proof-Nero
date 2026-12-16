import Q484.SignedFull.FamilySlopes

namespace Q484.Signed
open Module
variable {ι : Type} (M : Type) [Field M] [CharZero M]

noncomputable def rationalExtend (U : Submodule ℚ (ι → ℚ)) : Submodule M (ι → M) :=
  Submodule.span M (Set.range fun u : U => fun i => algebraMap ℚ M (u.val i))

theorem rationalExtend_mem (U : Submodule ℚ (ι → ℚ)) (x : ι → ℚ) :
    (fun i => algebraMap ℚ M (x i)) ∈ rationalExtend M U ↔ x ∈ U := by
  refine ⟨fun h => ?_, fun hx => Submodule.subset_span ⟨⟨x,hx⟩, rfl⟩⟩
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ M).injective)
  have descent (v : ι → M) (hv : v ∈ rationalExtend M U) :
      ∀ t : M, (fun i => l (t * v i)) ∈ U := by
    unfold rationalExtend at hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,rfl⟩ := hy
      intro t
      convert U.smul_mem (l t) u.property using 1
      funext i
      change l (t * algebraMap ℚ M (u.val i)) = l t * u.val i
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    | zero => intro t; simp; exact U.zero_mem
    | add y z _ _ hy hz =>
      intro t
      simpa only [Pi.add_apply, mul_add, map_add, Pi.add_def] using U.add_mem (hy t) (hz t)
    | smul a y _ hy =>
      intro t
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hy (t*a)
  convert descent _ h 1 using 1
  funext i
  rw [one_mul]
  exact (LinearMap.congr_fun hl (x i)).symm

theorem rationalExtend_injective :
    Function.Injective (rationalExtend (ι := ι) M) := by
  intro U V e
  ext x
  rw [← rationalExtend_mem M U, ← rationalExtend_mem M V, e]

theorem rationalExtend_pos [Fintype ι] (U : Submodule ℚ (ι → ℚ)) (hu : U ≠ ⊥) :
    Nonempty (Fin (finrank M (rationalExtend M U))) := by
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra! he
    exact hu (eq_bot_iff.mpr fun x hx => by rw [he x hx]; exact Submodule.zero_mem _)
  have hn : Nontrivial (rationalExtend M U) := by
    refine ⟨⟨⟨_,(rationalExtend_mem M U x).mpr hx⟩,0,fun e => nx ?_⟩⟩
    funext i
    apply (algebraMap ℚ M).injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun (congrArg Subtype.val e) i
  exact ⟨⟨0,Module.finrank_pos_iff.mpr hn⟩⟩

end Q484.Signed
