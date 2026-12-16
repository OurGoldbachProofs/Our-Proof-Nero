import Q473Plus.Surface.OperatorSmall

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime]

def SurfaceBCH (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (I J : Type) (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (P : Submodule ℤ_[p] (SurfaceEnd p)), (P : Set (SurfaceEnd p)) ∈ 𝓝 0 ∧
    (∀ x ∈ P, x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius) ∧
    (∀ x ∈ P, matrixLog hr (exp x) = x) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∃ (w t : SurfaceEnd p) (f : I → SurfaceEnd p),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = opBracket p x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord (opBracket p) p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∃ (w : SurfaceEnd p) (f : J → SurfaceEnd p),
      exp x * exp y * exp (-x) * exp (-y) = exp (opBracket p x y + w) ∧
      HasSum f w ∧ ∀ i, higherWord (opBracket p) p (Submodule.span ℤ_[p] {x,y}) 0 (f i))

def surfaceProfile (D c a b v w : ℤ_[p]) (L r : ℕ)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (count : ℕ → ℕ) : Prop :=
  ∃ (F : (SurfaceEnd p)ˣ) (U : Subgroup (SurfaceEnd p)ˣ),
    (∀ X, F.val (rationalVector p X) = rationalVector p (E X).val) ∧
    IsClosed (U : Set (SurfaceEnd p)ˣ) ∧
    (∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
      ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p r).map (rationalOperator p), exp x = g.val) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
      (B : LayerCoordinates p (Fin 4) A.Points),
    let ρ := dualFrame (LayerCoordinates.representation (Gal K) B).range F
    U ≤ ρ.range.topologicalClosure →
    ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ →
    ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower A p h) = p^(count h)

set_option maxHeartbeats 1200000 in
theorem surface_profiles (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    (D c v w : ℤ_[p]) (L : ℕ) (hc : c ∣ (p : ℤ_[p])^L)
    (a b : ℕ → ℤ_[p]) (hb : c ∣ b 0)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (count : ℕ → ℕ → ℕ)
    (layers : ∀ r : ℕ, 4*L ≤ r → ∀ h : ℕ, layer (matBracket ℤ_[p])
      (scaledF D ((p : ℤ_[p])^L) c (a 0) (b 0) p r) h =
      scaledF D ((p : ℤ_[p])^L) c (a h) (b h) p (r*2^h))
    (idx : ∀ r : ℕ, 4*L ≤ r → ∀ h : ℕ, 0 < h →
      ((surfaceProduct D ((p : ℤ_[p])^L) c (a h) (b h) v w).toAddSubgroup.map
        (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup =
      p^(count r h)) :
    ∀ᶠ r : ℕ in atTop, surfaceProfile D c (a 0) (b 0) v w L r E (count r) := by
  obtain ⟨I,J,hr,P,nbhd,small,left,series,comm⟩ := bch
  filter_upwards [op_small P nbhd,eventually_ge_atTop (4*L+12)] with r sub depth
  obtain ⟨F,U,hF,closed,mem,realize⟩ := surface_log_realization hr P small left series comm
    D c (a 0) (b 0) v w L r hc hb (by omega) (sub _ _ _ _ _) E
  refine ⟨F,U,hF,closed,mem,?_⟩
  intro K _ _ A B ρ lower upper h hh
  obtain ⟨l,span,act⟩ := realize K A B lower upper h hh
  rw [layers r (by omega) h] at span
  have hj : 4*L+3 ≤ r*2^h := (show 4*L+3 ≤ r by omega).trans (Nat.le_mul_of_pos_right r (by positivity))
  apply surface_primary_of_index analytic A B h
  exact (surface_index_exp A B h D c _ _ v w L _ hj E l span act).trans (idx r (by omega) h hh)

end Q473Plus.Surface
