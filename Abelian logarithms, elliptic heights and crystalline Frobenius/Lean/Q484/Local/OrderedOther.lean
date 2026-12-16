import Q484.Local.OrderedLoci
import Q484.Local.IncidenceCertificate

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Finset MvPolynomial
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {k σ T : Type} [Field k] [Finite σ] [Fintype T]

def orderedCoeffs (G : Ideal (MvPolynomial σ k)) (y : T → MvPolynomial σ k) :
    T → MvPolynomial σ k :=
  if h : ∃ b : T → MvPolynomial σ k, 1 - ∑ i, b i * y i ∈ G then h.choose else 0

theorem orderedGraphHit (L : Type) [NormedField L] [Algebra k L] [IsAlgClosed L]
    (G : Ideal (MvPolynomial σ k)) (y : T → MvPolynomial σ k)
    (empty : ∀ z : σ → L, (∀ p ∈ G, aeval z p = 0) → (∀ i, aeval z (y i) = 0) → False)
    {F : Type} [NormedField F] (ψ : MvPolynomial σ k →+* F)
    (hg : ∀ p ∈ G, ψ p = 0)
    (R : Subring F) (hR : ∀ t : R, ‖(t : F)‖ ≤ 1)
    (ultra : ∀ s t : F, ‖s + t‖ ≤ max ‖s‖ ‖t‖)
    (x : T → R) (hx : ∀ i, ψ (y i) = (x i : F))
    (B : ℝ) (ha : ∀ i, ‖ψ (orderedCoeffs G y i)‖ ≤ Real.exp B) :
    ∃ i, Real.exp (-B) ≤ hyperplaneDistance R hR ultra (x i) := by
  obtain ⟨m, _, b, hb⟩ := incidence_certificate L G y (fun _ : Unit => 1)
    (fun z hz hy _ => (empty z hz hy).elim)
  have he : ∃ a : T → MvPolynomial σ k, 1 - ∑ i, a i * y i ∈ G :=
    ⟨b (), by simpa using hb ()⟩
  have hc : (1 : MvPolynomial σ k) ^ 1 - ∑ i, orderedCoeffs G y i * y i ∈ G := by
    rw [pow_one, orderedCoeffs, dif_pos he]
    exact he.choose_spec
  exact incidence_distance G y (orderedCoeffs G y) 1 1 hc ψ hg (by simp)
    R hR ultra x hx B (by simpa using ha)

set_option maxHeartbeats 1200000 in
theorem orderedOther {K L I : Type} [Field K] [NormedField L] [Algebra K L] [IsAlgClosed L]
    (A : AbelianVariety K) {E : Over (Spec (.of K))} (j : E ⟶ A.variety)
    [IsClosedImmersion j.left] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (c : I) (cut : HyperplaneCut f c j.left)
    {Lab Fac Tor : Type} [Fintype Lab] [DecidableEq Lab] [Fintype Fac] [DecidableEq Fac]
    [Fintype Tor] [DecidableEq Tor]
    (label : Fac → Tor → (Over.mk (fieldSpecMap K L) ⟶ A.variety)) (g : ℕ)
    (u : Lab → Fac → Tor)
    (avoid : u ∉ (powersetCard (g+1) (univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S
        (productLoci (relativeSchemeLoci (fieldSpecMap K L) j label g S))))
    {Y : Type} [AddCommGroup Y] (embed : (Fac → Tor) ↪ Y)
    (good : Y → Prop) (x : Y)
    {F : Type} [NormedField F] (R : Subring F) (hR : ∀ t : R, ‖(t : F)‖ ≤ 1)
    (ultra : ∀ s t : F, ‖s + t‖ ≤ max ‖s‖ ‖t‖)
    (coord : Fac → Lab → R) (cost : Fac → Finset Lab → ℝ)
    (hc : ∀ a, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ cost a S)
    [Algebra k L]
    (graph : ∀ a, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab),
      ∃ (G : Ideal (MvPolynomial σ k)) (y : ↥S → MvPolynomial σ k)
        (ψ : MvPolynomial σ k →+* F),
        (∀ z : σ → L, (∀ p ∈ G, aeval z p = 0) → (∀ i, aeval z (y i) = 0) →
          ∃ t : Over.mk (fieldSpecMap K L) ⟶ A.variety, ∀ i ∈ S,
            ¬ Main.inChart ((label a (u i a) * t).left ≫ f) c) ∧
        (∀ p ∈ G, ψ p = 0) ∧ (∀ i : ↥S, ψ (y i) = (coord a i.val : F)) ∧
        (∀ i, ‖ψ (orderedCoeffs G y i)‖ ≤ Real.exp (cost a S)))
    (hg : ∀ i, ¬ good (x + embed (u i)) → ∃ a,
      hyperplaneDistance R hR ultra (coord a i) <
        Real.exp (-(∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost a S))) :
    (univ.filter fun i => ¬ good (x + embed (u i))).card ≤ Fintype.card Fac * g := by
  have hem := orderedLoci_chart A j f c cut label g u avoid
  let bad := fun a => univ.filter fun i => hyperplaneDistance R hR ultra (coord a i) <
    Real.exp (-(∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost a S))
  have hb (a : Fac) : (bad a).card ≤ g := by
    apply tuple_distance_count univ g (cost a) (fun i =>
      hyperplaneDistance R hR ultra (coord a i)) (hc a)
    intro S hs
    obtain ⟨G,y,ψ,lift,hψ,hy,ha⟩ := graph a S hs
    obtain ⟨i,hi⟩ := orderedGraphHit L G y (fun z hz h => hem a S hs (lift z hz h))
      ψ hψ R hR ultra (fun i => coord a i.val) hy (cost a S) ha
    exact ⟨i.val, i.property, hi⟩
  have sub : (univ.filter fun i => ¬ good (x + embed (u i))) ⊆ univ.biUnion bad := by
    intro i hi
    obtain ⟨a,ha⟩ := hg i (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const,smul_eq_mul,card_univ] using
    (sum_le_sum (s := (univ : Finset Fac)) (fun a _ => hb a))

end
end Q484.Local
