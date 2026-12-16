import Q473Plus.Cad.ConcreteReduction
namespace Q473Plus.Cad
open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    (H : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))

theorem reduceAt_anti : Antitone (fun j => (reduceAt H j).ker) := by
  intro j k h x hx
  obtain ⟨a,ha⟩ := (reduceAt_ker H k x).mp hx
  obtain ⟨b,hb⟩ := pow_dvd_pow (p : ℤ_[p]) h
  exact (reduceAt_ker H j x).mpr ⟨b • a,by rw [ha,hb,mul_smul]⟩

theorem reduceAt_sep (x : H) (hx : ∀ j, reduceAt H j x = 1) : x = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i k
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  let f := (PadicInt.toZModPow (p := p) j).mapMatrix (m := I)
  have e : f x.val.val = f 1 := by
    rw [map_one]
    exact congrArg Units.val (hx j)
  exact congrArg (fun M : Matrix I I (ZMod (p^j)) => M i k) e

theorem reduceAt_closed (j : ℕ) (y : Matrix.GeneralLinearGroup I (ZMod (p^j))) :
    IsClosed {x | reduceAt H j x = y} := by
  have cl : IsClosed ((reduceAt H j).ker : Set H) := by
    let f := fun a : Matrix I I ℤ_[p] => (p : ℤ_[p])^j • a
    letI : CompactSpace (Matrix I I ℤ_[p]) := inferInstanceAs (CompactSpace (I → I → ℤ_[p]))
    have cf : Continuous f := by unfold f; fun_prop
    have c : Continuous (fun x : H => x.val.val - 1) :=
      (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
    have eq : ((reduceAt H j).ker : Set H) = (fun x : H => x.val.val - 1) ⁻¹' Set.range f := by
      ext x
      exact (reduceAt_ker H j x).trans (exists_congr fun a => eq_comm)
    rw [eq]
    exact (isCompact_range cf).isClosed.preimage c
  by_cases h : ∃ x, reduceAt H j x = y
  · obtain ⟨z,rfl⟩ := h
    have eq : {x | reduceAt H j x = reduceAt H j z} =
        (fun x : H => x * z⁻¹) ⁻¹' ((reduceAt H j).ker : Set H) := by
      ext x
      simp [MonoidHom.mem_ker,mul_inv_eq_one]
    rw [eq]
    exact cl.preimage (continuous_id.mul continuous_const)
  · rw [show {x | reduceAt H j x = y} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => h ⟨x,hx⟩)]
    exact isClosed_empty
end Q473Plus.Cad
