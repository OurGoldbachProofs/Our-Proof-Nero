import Q484.Division.PadicRat

namespace Q484.Division
open Topology UniformSpace

variable (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [CharZero K]
  [CompleteSpace K]

omit [CharZero K] in
private theorem extend_induced_metric {α : Type} (i : α → ℚ_[p]) (j : α → K)
    (hinj : Function.Injective i) (hd : DenseRange i)
    (h : ∀ a b, dist (j a) (j b) = dist (i a) (i b)) :
    ∃ f : ℚ_[p] → K, Continuous f ∧ ∀ q, f (i q) = j q := by
  let : MetricSpace α := MetricSpace.induced i hinj inferInstance
  have hi : Isometry i := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry j := Isometry.of_dist_eq h
  have he := hi.isUniformInducing.isDenseInducing hd
  exact ⟨he.extend j,
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hj.uniformContinuous).continuous,
    fun q => he.extend_eq hj.continuous q⟩

/-- Extend the isometric copy of the rationals for the induced p-adic metric. -/
private theorem padic_extension
    (h : ∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℚ_[p])‖) :
    ∃ f : ℚ_[p] → K, Continuous f ∧ ∀ q : ℚ, f q = q := by
  refine extend_induced_metric p K (fun q : ℚ => (q : ℚ_[p])) (fun q => (q : K))
    Rat.cast_injective (Padic.denseRange_ratCast p) ?_
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← Rat.cast_sub, ← Rat.cast_sub, h]

omit [CharZero K] [CompleteSpace K] in
private theorem padic_extension_binary (f : ℚ_[p] → K) (hf : Continuous f)
    (hr : ∀ q : ℚ, f q = q) (a : ℚ_[p] → ℚ_[p] → ℚ_[p]) (b : K → K → K)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    (hrat : ∀ x y : ℚ, f (a x y) = b x y) (x y : ℚ_[p]) :
    f (a x y) = b (f x) (f y) := by
  have hc : Continuous (fun z : ℚ_[p] × ℚ_[p] => f (a z.1 z.2)) := hf.comp ha
  have hd : Continuous (fun z : ℚ_[p] × ℚ_[p] => b (f z.1) (f z.2)) :=
    hb.comp ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
  have he : ∀ z : ℚ_[p] × ℚ_[p], f (a z.1 z.2) = b (f z.1) (f z.2) := by
    intro z
    refine DenseRange.induction_on
      ((Padic.denseRange_ratCast p).prodMap (Padic.denseRange_ratCast p)) z
      (isClosed_eq hc hd) ?_
    rintro ⟨r, s⟩
    change f (a r s) = b (f r) (f s)
    rw [hr, hr, hrat]
  exact he (x, y)

/-- The chosen normalization at p determines a normed algebra over the p-adics. -/
@[instance_reducible] noncomputable def padicNormedAlgebra [IsUltrametricDist K]
    (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) : NormedAlgebra ℚ_[p] K := by
  have h := norm_ratCast_eq_padic p K hp
  let f := (padic_extension p K h).choose
  have hf : Continuous f := (padic_extension p K h).choose_spec.1
  have hr : ∀ q : ℚ, f q = q := (padic_extension p K h).choose_spec.2
  have hn (a : ℚ_[p]) : ‖f a‖ = ‖a‖ := by
    refine DenseRange.induction_on (Padic.denseRange_ratCast p) a
      (isClosed_eq hf.norm continuous_norm) ?_
    intro q
    rw [hr, h]
  let g : ℚ_[p] →+* K := {
    toFun := f
    map_zero' := by simpa using hr 0
    map_one' := by simpa using hr 1
    map_add' := padic_extension_binary p K f hf hr (· + ·) (· + ·)
      continuous_add continuous_add (fun x y => by rw [← Rat.cast_add, hr, Rat.cast_add])
    map_mul' := padic_extension_binary p K f hf hr (· * ·) (· * ·)
      continuous_mul continuous_mul (fun x y => by rw [← Rat.cast_mul, hr, Rat.cast_mul]) }
  letI := g.toAlgebra
  refine { norm_smul_le := ?_ }
  intro a x
  change ‖f a * x‖ ≤ ‖a‖ * ‖x‖
  rw [norm_mul, hn]

end Q484.Division
