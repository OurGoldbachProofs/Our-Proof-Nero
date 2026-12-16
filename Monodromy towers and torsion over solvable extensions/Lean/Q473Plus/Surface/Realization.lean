import Q473Plus.Surface.DualFrame
import Q473Plus.Surface.OperatorBracket
import Q473Plus.Surface.OperatorSpace

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {I J : Type}

set_option maxHeartbeats 1600000 in
theorem surface_log_realization (hr : 0 < (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (P : Submodule ℤ_[p] (SurfaceEnd p))
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : SurfaceEnd p) (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : SurfaceEnd p) (f : I → SurfaceEnd p),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = opBracket p x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord (opBracket p) p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (comm : ∀ x ∈ P, ∀ y ∈ P, ∃ (w : SurfaceEnd p) (f : J → SurfaceEnd p),
      exp x * exp y * exp (-x) * exp (-y) = exp (opBracket p x y + w) ∧
      HasSum f w ∧ ∀ i, higherWord (opBracket p) p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (D c a b v w : ℤ_[p]) (L r : ℕ) (hc : c ∣ (p : ℤ_[p])^L) (hb : c ∣ b)
    (large : 2*L+12 ≤ r)
    (le : (scaledF D ((p : ℤ_[p])^L) c a b p r).map (rationalOperator p) ≤ P)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w) :
    ∃ (F : (SurfaceEnd p)ˣ) (U : Subgroup (SurfaceEnd p)ˣ),
      (∀ X, F.val (rationalVector p X) = rationalVector p (E X).val) ∧
      IsClosed (U : Set (SurfaceEnd p)ˣ) ∧
      (∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
        ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p r).map (rationalOperator p), exp x = g.val) ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (B : LayerCoordinates p (Fin 4) A.Points),
      let ρ := dualFrame (LayerCoordinates.representation (Gal K) B).range F
      U ≤ ρ.range.topologicalClosure →
      ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ →
      ∀ h : ℕ, 0 < h →
      ∃ log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
        Matrix (Fin 4) (Fin 4) ℤ_[p],
      Submodule.span ℤ_[p] (Set.range log) =
        layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) c a b p r) h ∧
      ∀ i X, ∃ f : ℕ → Fin 4 → ℤ_[p],
      HasSum f ((E (integralTranspose (LayerCoordinates.representation (Gal K) B).range
        h i X - X)).val - log i *ᵥ (E X).val) ∧
      ∀ k : ℕ, (Nat.factorial (k+2) : ℤ_[p]) • f k = (log i)^(k+2) *ᵥ (E X).val := by
  letI := surface_continuous_smul p
  letI := surface_torsion_free p
  letI := surface_totally_disconnected p
  obtain ⟨F,hF⟩ := rational_frame (pow_ne_zero L (NeZero.ne (p : ℤ_[p]))) E
  obtain ⟨U,closed,mem,inc,image⟩ := surface_exp_layers hr (opBracket p) opBracket_jacobi
    P small left series comm D c a b L r hc hb large (rationalOperator p) opBracket_integral le
  refine ⟨F,U,hF,closed,mem,?_⟩
  intro K _ _ A B ρ lower upper h hh
  cases h with
  | zero => omega
  | succ n =>
    exact actual_log hr A B ρ U lower upper D _ c a b v w r (by omega) E
      (fun x hx => small x (le hx)) (fun x hx => left x (le hx)) mem n _
      (inc _) (image _) (dualFrame_action _ E F hF _)

end Q473Plus.Surface

