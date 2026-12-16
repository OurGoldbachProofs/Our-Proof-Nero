import Q473Plus.Elliptic.Congruence
import Q473Plus.Elliptic.FirstLayer

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime]

def standard (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])) :
    H →* Matrix (Fin 2) (Fin 2) ℤ_[p] where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem residual_step (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (j : ℕ) (v : Fin 2 → ZMod (p^1)) (hv : v ≠ 0) (fixed : v ∈ matrixFixed H 1 j) :
    Subgroup.derivedSeries H (j+2) ≤ congruence (standard H) (p : ℤ_[p]) := by
  letI : Fact (Nat.Prime (p^1)) := ⟨by simpa using (Fact.out : Nat.Prime p)⟩
  let π := (PadicInt.toZModPow (p := p) 1).mapMatrix (m := Fin 2)
  let r := π.toMonoidHom.comp (standard H)
  have det (g : H) (hg : g ∈ Subgroup.derivedSeries H (j+1)) :
      (r g).det = 1 := det_derived r _ (by omega) g hg
  have fix (g : H) (hg : g ∈ Subgroup.derivedSeries H (j+1)) :
      (r g).mulVec v = v :=
    fixed g (Subgroup.derivedSeries_antitone H (Nat.le_succ j) hg)
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  have comm := shear_commute (r g) (r h) v hv (fix g hg) (fix h hh) (det g hg) (det h hh)
  have image : π (standard H ⁅g,h⁆) = 1 := by
    change r ⁅g,h⁆ = 1
    rw [show ⁅g,h⁆ = (g*h)*(h*g)⁻¹ by simp [commutatorElement_def,mul_assoc],
      map_mul,map_mul,comm,← map_mul,← map_mul,mul_inv_cancel,map_one]
  have diff : π (standard H ⁅g,h⁆ - 1) = 0 := by rw [map_sub,image,map_one,sub_self]
  have entry (i k : Fin 2) : (p : ℤ_[p]) ∣ (standard H ⁅g,h⁆ - 1) i k := by
    have h0 : PadicInt.toZModPow 1 ((standard H ⁅g,h⁆ - 1) i k) = 0 :=
      congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod (p^1)) => A i k) diff
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at h0
    exact h0
  choose X hX using entry
  refine ⟨Matrix.of X,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  apply Matrix.ext
  intro i k
  exact hX i k

theorem deep_congruence (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (j : ℕ) (v : Fin 2 → ZMod (p^1)) (hv : v ≠ 0) (fixed : v ∈ matrixFixed H 1 j) :
    Subgroup.derivedSeries H (j+4) ≤ congruence (standard H) (4 * (p : ℤ_[p])) := by
  have h := residual_step H j v hv fixed
  have k := (Subgroup.commutator_mono h h).trans (square_congruence (standard H) _)
  have t := (Subgroup.commutator_mono k k).trans (square_congruence (standard H) _)
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ]
  intro g hg
  obtain ⟨X,hX⟩ := t hg
  have dv : 4 * (p : ℤ_[p]) ∣ (p*p : ℤ_[p]) * (p*p) := by
    by_cases hp : p = 2
    · subst p
      exact ⟨2,by ring⟩
    · have hu : IsUnit (4 : ℤ_[p]) := by
        have h4 : ¬ p ∣ 4 := by
          have ht := (Fact.out : Nat.Prime p).two_le
          intro hd
          have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
          interval_cases p <;> first | contradiction | norm_num at hd | exact (by
            have := (Fact.out : Nat.Prime 4); norm_num at this)
        have hne : PadicInt.toZMod (4 : ℤ_[p]) ≠ 0 := by
          have hn : PadicInt.toZMod (↑(4 : ℕ) : ℤ_[p]) ≠ 0 := by
            rw [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
            exact h4
          exact hn
        rw [Ne,← RingHom.mem_ker,PadicInt.ker_toZMod] at hne
        exact Classical.byContradiction hne
      obtain ⟨u,hu⟩ := hu
      refine ⟨(↑(u⁻¹) : ℤ_[p]) * p^3,?_⟩
      rw [← hu]
      calc
        _ = (↑u : ℤ_[p]) * ↑(u⁻¹) * p^4 := by rw [Units.mul_inv]; ring
        _ = _ := by ring
  obtain ⟨a,ha⟩ := dv
  exact ⟨a • X,by rw [hX,ha,mul_smul]⟩

end Q473Plus.Elliptic.Theta
