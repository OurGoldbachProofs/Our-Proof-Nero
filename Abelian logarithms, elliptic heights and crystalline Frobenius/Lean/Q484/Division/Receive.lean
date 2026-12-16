import Q484.Division.Places
import Q484.Division.Normalized
import Q484.Division.ValuedCompletion
import Q484.Division.LocalRing
import Q484.Upper.NodeLocal

namespace Q484.Division
open NumberField IsDedekindDomain Q484.Upper
noncomputable section

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [hw : place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

def receiveAbs : AbsoluteValue F ℝ :=
  pNorm p (vPrime (NeZero.ne place) v) hp.out (placeAbove_mem (NeZero.ne place) v hw)

abbrev receiveField := ValuedCompletion (receiveAbs F p place v)

instance receive_ultrametric : IsUltrametricDist (receiveField F p place v) :=
  valuedCompletion_ultra _ (pNorm_nonarch p _ hp.out (placeAbove_mem (NeZero.ne place) v hw))

theorem receive_dense : DenseRange (algebraMap F (receiveField F p place v)) :=
  denseRange_valuedCompletion _

theorem receive_ultra (x y : receiveField F p place v) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

theorem receive_norm : ‖algebraMap F (receiveField F p place v) (p : F)‖ = (p : ℝ)⁻¹ := by
  rw [norm_valuedCompletion]
  exact pNorm_prime p (vPrime (NeZero.ne place) v) hp.out (placeAbove_mem (NeZero.ne place) v hw)

theorem receive_norm_cast : ‖(p : receiveField F p place v)‖ = (p : ℝ)⁻¹ := by
  simpa only [map_natCast] using receive_norm F p place v

theorem receive_unit (u : 𝓞 F) (hu : u ∉ v.val) :
    ‖algebraMap F (receiveField F p place v) (algebraMap (𝓞 F) F u)‖ = 1 := by
  rw [norm_valuedCompletion]
  exact pNorm_unit p (vPrime (NeZero.ne place) v) hp.out (placeAbove_mem (NeZero.ne place) v hw) u hu

theorem receive_ball (x : F) :
    ‖algebraMap F (receiveField F p place v) x‖ ≤ 1 ↔
      (vPrime (NeZero.ne place) v).valuation F x ≤ 1 := by
  rw [norm_valuedCompletion]
  exact pNorm_le_one_iff p (vPrime (NeZero.ne place) v) hp.out (placeAbove_mem (NeZero.ne place) v hw) x

theorem receive_compatible (x : F) (h : ‖algebraMap F (receiveField F p place v) x‖ ≤ 1) :
    (vPrime (NeZero.ne place) v).valuation F x ≤ 1 :=
  (receive_ball F p place v x).mp h

theorem receive_localRing (x : F) :
    ‖algebraMap F (receiveField F p place v) x‖ ≤ 1 ↔ x ∈ nodeRing F v.val := by
  rw [receive_ball, valuation_le_one_iff_denominator]
  exact ⟨fun h _ => h, nodeRing_frac F v.val (placeAbove_maximal (NeZero.ne place) v) x⟩

theorem receive_hr (x : F) (h : ‖algebraMap F (receiveField F p place v) x‖ ≤ 1) :
    x ∈ nodeRing F v.val := (receive_localRing F p place v x).mp h

end
end Q484.Division
