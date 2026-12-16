import Q473Plus.Exact.DynkinChart
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A]
    [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

noncomputable def commSpace (S : Submodule ℚ_[p] A) : Submodule ℚ_[p] A :=
  Submodule.span ℚ_[p] {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z}

theorem rational_bch (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (formula : formalDynkin hr B) (S : Submodule ℚ_[p] A)
    (closed : ∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) :
    ∃ U ∈ 𝓝 (0 : A), ∀ x ∈ U, ∀ y ∈ U, x ∈ S → y ∈ S →
      matrixLog hr (exp x * exp y) - (x+y) ∈ commSpace S := by
  obtain ⟨F,G,h⟩ := matrixRemainder hr
  obtain ⟨⟨m,w,hw⟩,_⟩ := formula F G h
  obtain ⟨U,hu,series⟩ := pairNeighborhood
    (fun x y => HasSum (fun n => F n fun _ => (x,y)) (matrixLog hr (exp x * exp y) -
      (x+y+(2 : ℚ_[p])⁻¹ • (x*y-y*x)))) (h.mono fun _ hh => hh.1)
  refine ⟨U,hu,?_⟩
  intro x hx y hy sx sy
  have letter (l : DynkinLetter) : l.eval x y ∈ S := by
    cases l
    · exact sx
    · exact sy
    · exact S.neg_mem sx
    · exact S.neg_mem sy
  have comm (a b : A) (ha : a ∈ S) (hb : b ∈ S) : a*b-b*a ∈ commSpace S :=
    Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
  have mem (a b : DynkinLetter) (l : List DynkinLetter) :
      let z := nested B (a.eval x y) (b.eval x y) (l.map (DynkinLetter.eval x y))
      z ∈ S ∧ z ∈ commSpace S := by
    induction l with
    | nil =>
      simp only [List.map_nil,nested,br]
      exact ⟨closed _ (letter a) _ (letter b),comm _ _ (letter a) (letter b)⟩
    | cons c l ih =>
      simp only [List.map_cons,nested,br]
      exact ⟨closed _ (letter c) _ ih.1,comm _ _ (letter c) ih.1⟩
  have tail : matrixLog hr (exp x * exp y) - (x+y+(2 : ℚ_[p])⁻¹ • (x*y-y*x)) ∈ commSpace S := by
    apply (commSpace S).isClosed_of_finiteDimensional.mem_of_tendsto (series x hx y hy)
    refine Eventually.of_forall fun s => (commSpace S).sum_mem fun n _ => ?_
    rw [hw]
    exact (commSpace S).sum_mem fun i _ => (commSpace S).smul_mem _
      (mem (w n i).u (w n i).v (w n i).zs).2
  have both := (commSpace S).add_mem tail ((commSpace S).smul_mem (2 : ℚ_[p])⁻¹ (comm x y sx sy))
  convert both using 1
  abel
end Q473Plus.Exact
