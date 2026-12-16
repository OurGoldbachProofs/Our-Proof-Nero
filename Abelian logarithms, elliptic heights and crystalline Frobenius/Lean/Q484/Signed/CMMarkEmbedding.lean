import Q484.Signed.CMMarkField
import Q484.Division.Receive

namespace Q484.Signed
open Q484.HeightGrid Q484.Division IsDedekindDomain NumberField
noncomputable section

variable {I J K : Type} [NormedField K] [CharZero K] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] K] (x : MarkParam I J → K) (M : IntermediateField ℚ_[p] K)
  (hx : ∀ i, x i ∈ M)

include hx in
theorem cm_mark_mem (z : K) (hz : z ∈ cmMarkField x) : z ∈ M := by
  unfold cmMarkField at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact hx i
  | algebraMap a => exact SubfieldClass.ratCast_mem M a
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb
  | inv a _ ha => exact inv_mem ha

def cmMarkEmbedding : ↥(cmMarkField x) →ₐ[ℚ] M where
  toFun z := ⟨z.val,cm_mark_mem x M hx z.val z.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' a := by
    apply Subtype.ext
    change algebraMap ℚ K a = M.val (algebraMap ℚ M a)
    simp

theorem cmMarkEmbedding_norm (z : ↥(cmMarkField x)) :
    ‖cmMarkEmbedding x M hx z‖ = ‖z‖ := rfl

theorem cmMarkEmbedding_isometry : Isometry (cmMarkEmbedding x M hx) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [dist_eq_norm,dist_eq_norm,← map_sub,cmMarkEmbedding_norm]

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (emb : ∀ v, M →ₐ[ℚ] receiveField F p place v)
    (v : ↥(primesOverFinset place (𝓞 F)))

def cmMarkReceive : ↥(cmMarkField x) →ₐ[ℚ] receiveField F p place v :=
  (emb v).comp (cmMarkEmbedding x M hx)

theorem cmMarkReceive_apply (i : MarkParam I J) :
    cmMarkReceive x M hx F place emb v (cmMarkLift x i) = emb v ⟨x i,hx i⟩ := rfl

theorem cmMarkReceive_isometry (iso : ∀ w, Isometry (emb w)) :
    Isometry (cmMarkReceive x M hx F place emb v) :=
  (iso v).comp (cmMarkEmbedding_isometry x M hx)

theorem cmMarkReceive_norm (iso : ∀ w, Isometry (emb w)) (z : ↥(cmMarkField x)) :
    ‖cmMarkReceive x M hx F place emb v z‖ = ‖z‖ := by
  simpa only [map_zero,dist_zero_right] using
    (cmMarkReceive_isometry x M hx F place emb v iso).dist_eq z 0

theorem cmMarkReceive_lift_norm (iso : ∀ w, Isometry (emb w)) (i : MarkParam I J) :
    ‖cmMarkReceive x M hx F place emb v (cmMarkLift x i)‖ = ‖x i‖ :=
  cmMarkReceive_norm x M hx F place emb v iso (cmMarkLift x i)

end
end Q484.Signed
