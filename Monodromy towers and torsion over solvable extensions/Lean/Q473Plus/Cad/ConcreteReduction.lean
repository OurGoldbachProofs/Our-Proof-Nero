import Q473Plus.Cad.IntegralPower
import Q473.Limit.PadicReduction
namespace Q473Plus.Cad
open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    (H : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
noncomputable def reduceAt (j : ℕ) : H →* Matrix.GeneralLinearGroup I (ZMod (p^j)) :=
  (Units.map ((PadicInt.toZModPow (p := p) j).mapMatrix (m := I)).toMonoidHom).comp H.subtype

theorem reduceAt_ker (j : ℕ) (x : H) :
    x ∈ (reduceAt H j).ker ↔ ∃ a : Matrix I I ℤ_[p], x.val.val - 1 = (p : ℤ_[p])^j • a := by
  let f := (PadicInt.toZModPow (p := p) j).mapMatrix (m := I)
  have eq : x ∈ (reduceAt H j).ker ↔ f (x.val.val - 1) = 0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact ⟨fun h => congrArg Units.val (show reduceAt H j x = 1 from h),fun h => Units.ext h⟩
  rw [eq]
  constructor
  · intro h
    have div (i k : I) : (p : ℤ_[p])^j ∣ (x.val.val - 1) i k := by
      rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
      exact congrArg (fun M : Matrix I I (ZMod (p^j)) => M i k) h
    choose a ha using div
    exact ⟨Matrix.of a,Matrix.ext fun i k => ha i k⟩
  · rintro ⟨a,ha⟩
    apply Matrix.ext
    intro i k
    change PadicInt.toZModPow j ((x.val.val - 1) i k) = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,ha]
    exact ⟨a i k,rfl⟩

theorem reduceAt_power (j : ℕ) (hj : 0 < j) (x : H) (hx : x ∈ (reduceAt H j).ker) :
    x^p ∈ (reduceAt H (j+1)).ker := by
  rw [reduceAt_ker,Subgroup.coe_pow,Units.val_pow_eq_pow_val]
  exact integral_power hj _ ((reduceAt_ker H j x).mp hx)
end Q473Plus.Cad
