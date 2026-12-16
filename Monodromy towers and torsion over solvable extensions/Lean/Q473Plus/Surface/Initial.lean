import Q473Plus.Surface.BracketDerived
import Q473Plus.Exact.MatrixExponential
import Q473Plus.Exact.ProductModulo

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Exact Q473Plus.Lie Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A I : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]

set_option maxHeartbeats 600000 in
theorem surface_exp_image (hr : 0 < (expSeries ℚ_[p] A).radius)
    (D c a b : ℤ_[p]) (L r : ℕ) (hc : c ∣ (p : ℤ_[p])^L)
    (hb : c ∣ b) (large : 2*L+12 ≤ r)
    (ι : Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]] A)
    (small : ∀ x ∈ scaledF D ((p : ℤ_[p])^L) c a b p r,
      ι x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ scaledF D ((p : ℤ_[p])^L) c a b p r, matrixLog hr (exp (ι x)) = ι x)
    (series : ∀ x ∈ scaledF D ((p : ℤ_[p])^L) c a b p r,
      ∀ y ∈ scaledF D ((p : ℤ_[p])^L) c a b p r,
      ∃ (z t : Matrix (Fin 4) (Fin 4) ℤ_[p]) (f : I → Matrix (Fin 4) (Fin 4) ℤ_[p]),
        exp (ι x) * exp (ι y) = exp (ι (x+y+z)) ∧
        (2 : ℤ_[p]) • t = matBracket ℤ_[p] x y ∧ HasSum f (z-t) ∧
        ∀ i, higherWord (matBracket ℤ_[p]) p (scaledF D ((p : ℤ_[p])^L) c a b p r) 0 (f i)) :
    ∃ U : Subgroup Aˣ, (∀ g : Aˣ, g ∈ U ↔
      ∃ x ∈ scaledF D ((p : ℤ_[p])^L) c a b p r, exp (ι x) = g.val) ∧
      (fun g : Aˣ => matrixLog hr g.val) '' (U : Set Aˣ) =
        ((scaledF D ((p : ℤ_[p])^L) c a b p r).map ι : Set A) := by
  let M := scaledF D ((p : ℤ_[p])^L) c a b p r
  have fg : M.FG := IsNoetherian.noetherian _
  have power : ∀ x ∈ M, ∀ y ∈ M, matBracket ℤ_[p] x y ∈ scaled (p : ℤ_[p]) 12 M := by
    intro x hx y hy
    exact scaled_surface_depth D c a b (p : ℤ_[p]) L r 12 hc hb large
      (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
  have bch : ∀ x ∈ M.map ι, ∀ y ∈ M.map ι, ∃ z ∈ M.map ι,
      exp x * exp y = exp (x+y+(p : ℤ_[p]) • z) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,t,f,eq,half,sum,words⟩ := series x hx y hy
    obtain ⟨u,hu,eu⟩ := productModulo _ M fg surface_jacobi power x y z t hx hy half f sum words
    exact ⟨ι u,⟨u,hu,rfl⟩,by rw [eq,← eu,map_add,map_add,map_smul]⟩
  obtain ⟨U,mem,e,logeq,_⟩ := expSubgroup hr (M.map ι)
    (by rintro _ ⟨x,hx,rfl⟩; exact small x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact left x hx) bch
  refine ⟨U,fun g => (mem g).trans ?_,?_⟩
  · constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,eq⟩
      exact ⟨x,hx,eq⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨ι x,⟨x,hx,rfl⟩,eq⟩
  · ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      change matrixLog hr g.val ∈ M.map ι
      rw [← show (e ⟨g,hg⟩).val = matrixLog hr g.val from logeq ⟨g,hg⟩]
      exact (e ⟨g,hg⟩).property
    · intro hx
      obtain ⟨g,eq⟩ := e.surjective ⟨x,hx⟩
      exact ⟨g.val,g.property,(logeq g).symm.trans (congrArg Subtype.val eq)⟩

end Q473Plus.Surface

