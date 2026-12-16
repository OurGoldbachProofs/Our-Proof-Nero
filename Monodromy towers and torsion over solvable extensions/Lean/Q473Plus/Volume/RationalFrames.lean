import Q473Plus.Volume.Frames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)
    {K : Type} [Field K] [Algebra ℂ K] (u : ∀ i, R i →ₗ[ℂ] K)

/-- The rational section space is the intersection of the images of the
regular lattices inside the generic fibre. -/
noncomputable def rationalFrames (i₀ : I)
    (meet : ∀ i, ∃ o, left o = i₀ ∧ right o = i)
    (inj : ∀ i, Function.Injective (u i))
    (transport : ∀ o x y, F o x = ↑(a o) * G o y ↔
      u (left o) x = u (right o) y) :
    frameSections left right F G a ≃ₗ[ℂ] ↥(⨅ i, LinearMap.range (u i)) := by
  have equal (s : frameSections left right F G a) (i : I) :
      u i₀ (s.val i₀) = u i (s.val i) := by
    obtain ⟨o, hl, hr⟩ := meet i
    have h := (transport o _ _).mp (s.property o)
    exact (congrArg (fun k => u k (s.val k)) hl.symm).trans
      (h.trans (congrArg (fun k => u k (s.val k)) hr))
  let f := (u i₀).comp (frameEval left right F G a i₀)
  have hf (s : frameSections left right F G a) : f s ∈ ⨅ i, LinearMap.range (u i) :=
    (Submodule.mem_iInf (fun i => LinearMap.range (u i))).mpr
      fun i => ⟨s.val i, (equal s i).symm⟩
  refine LinearEquiv.ofBijective (f.codRestrict _ hf) ⟨?_, ?_⟩
  · intro s t h
    have he : u i₀ (s.val i₀) = u i₀ (t.val i₀) := congrArg Subtype.val h
    apply Subtype.ext
    funext i
    exact inj i ((equal s i).symm.trans (he.trans (equal t i)))
  · intro y
    have hy : ∀ i, ∃ x : R i, u i x = y.val :=
      (Submodule.mem_iInf (fun i => LinearMap.range (u i))).mp y.property
    choose s hs using hy
    refine ⟨⟨s, ?_⟩, Subtype.ext (hs i₀)⟩
    intro o
    exact (transport o _ _).mpr ((hs _).trans (hs _).symm)

end Q473Plus.Volume.Cartier
