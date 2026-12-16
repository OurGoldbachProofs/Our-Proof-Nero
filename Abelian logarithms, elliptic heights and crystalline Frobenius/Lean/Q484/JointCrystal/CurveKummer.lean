import Q484.JointCrystal.CurveKummerComm
import Q484.Height.PureTorsion

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
noncomputable section
variable {I K : Type} [Field K] (E E₀ : WeierstrassCurve.Affine K)
  (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
  (p : ℕ) [Fact p.Prime]

abbrev curveKernelPair := weierstrassKernel E L p ⊓ weierstrassKernel E₀ L p

theorem curveKummer_pair
    (basis : killedBy p (Point (E.baseChange L)) ≃+ (ZMod p × ZMod p))
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : Function.Surjective (fun a : Point (E.baseChange L) => p • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < p)
    (ht : (2 : ZMod p) ≠ 0)
    (s : L ≃ₐ[K] L) (hs₀ : s ∈ weierstrassKernel E₀ L p)
    (hs : letI := weierstrassAction E L
          ∀ z : killedBy p (Point (E.baseChange L)), s • z.val = -z.val)
    (u : I → ZMod p × ZMod p) :
    letI := weierstrassAction E L
    let l : Nat.Primes := ⟨p, Fact.out⟩
    ∃ h : curveKernelPair E E₀ L p, ∀ i,
      h.val • q l 0 i - q l 0 i = (basis.symm (u i)).val := by
  letI := weierstrassAction E L
  let l : Nat.Primes := ⟨p, Fact.out⟩
  let v : I → ZMod p × ZMod p := fun i => (-(u i).1 / 2, -(u i).2 / 2)
  obtain ⟨g,hg⟩ := weierstrassKummer_of_adelic_index E L P q hq step l basis div finiteIndex large v
  have h₀ : curveComm s g.val ∈ weierstrassKernel E₀ L p := by
    letI := weierstrassAction E₀ L
    exact curveComm_second (A := Point (E₀.baseChange L)) p s g.val hs₀
  have h₁ : curveComm s g.val ∈ weierstrassKernel E L p :=
    curveComm_fix p s g.val hs g.property
  refine ⟨⟨curveComm s g.val,h₁,h₀⟩, ?_⟩
  intro i
  have hd : g.val • q l 0 i - q l 0 i = (basis.symm (v i)).val := by
    rw [← hg]
    exact weierstrassKummer_diff E L p basis P (q l 0) (hq l) g i
  have hv : -(v i) - v i = u i := by
    apply Prod.ext <;> simp [v] <;> field_simp <;> ring
  change curveComm s g.val • q l 0 i - q l 0 i = _
  rw [curveComm_diff p s g.val hs g.property _ _ (hq l i)
    (weierstrassBasePoint_fixed E L (P i)), hd, ← hv, map_sub, map_neg]
  rfl

end
end Q484.JointCrystal
