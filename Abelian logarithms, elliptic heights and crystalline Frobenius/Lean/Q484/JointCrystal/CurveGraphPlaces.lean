import Q484.JointCrystal.CurveGraphUnit
import Q484.JointCrystal.CurveUniformGraph

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.AddSection

variable {K I : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {B : Fin 3 → Type} [∀ r, CommRing (B r)] [∀ r, Algebra K (B r)]
    (f : ∀ r, factor (K := K) B r ⟶ A.variety)
    (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r)))
    (D : Model A B f)

include hx in
theorem curve_graph_at_places (g : Γ(D.T.left, ⊤)ˣ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ φ : ∀ r, B r →ₐ[K] F,
          (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2 →
          (∀ r i, ∃ z, curveFrameInclusion w z = φ r (x r i)) →
          ∃ u : Over.mk (fieldSpecMap K F) ⟶ D.T, (∀ r, u ≫ D.p r = chartPull (φ r)) ∧
            ∃ t : (Localization.AtPrime w)ˣ, ev u g.val = curveFrameInclusion w t := by
  obtain ⟨P,Q,_,_,eval⟩ := graphChartUnitPolynomials f x hx D g
  obtain ⟨S,hS,good⟩ := curve_uniform_graph_units (fun b : Bool => if b then P else Q)
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv φ hφ localCoord
  choose z hz using localCoord
  obtain ⟨u,hu,hP,_,prod⟩ := eval F φ hφ
  have he : (fun j : Fin 3 × I => curveFrameInclusion w (z j.1 j.2)) =
      fun j => φ j.1 (x j.1 j.2) := funext fun j => hz j.1 j.2
  have h := good q hq hn v hv hvq F w (fun j => z j.1 j.2) true false
  dsimp at h
  rw [he] at h
  exact ⟨u,hu,by rw [← hP]; exact h prod⟩

end Q484.JointCrystal
