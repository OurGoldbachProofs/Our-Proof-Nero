import Q473Plus.Cad.IncidenceDominance

open Set TopologicalSpace

namespace Q473Plus.Cad

theorem incidence_open {C S X : Type*} [TopologicalSpace C] [NoetherianSpace C]
    [TopologicalSpace S] [IrreducibleSpace S] (cfg : X → C) (pt : X → S)
    (good : X → Prop)
    (step : ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      (∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        Dense (pt '' {x | ¬ good x ∧ cfg x ∈ (Z : Set C) ∩ U})) →
      ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
        ∀ x, cfg x ∈ (Z : Set C) ∩ V → good x) :
    ∃ W : Set S, IsOpen W ∧ W.Nonempty ∧ ∀ x, pt x ∈ W → good x := by
  classical
  let B := {x | ¬ good x}
  by_cases h : Dense (pt '' B)
  · have hd : DenseRange (fun x : B => pt x.val) := by
      intro s
      exact closure_mono (by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩) (h s)
    obtain ⟨Z,hirr,hZ⟩ := dominant_incidence (fun x : B => cfg x.val) _ hd
    have hd' (U : Set C) (hu : IsOpen U) (hn : ((Z : Set C) ∩ U).Nonempty) :
        Dense (pt '' {x | ¬ good x ∧ cfg x ∈ (Z : Set C) ∩ U}) := by
      intro s
      refine closure_mono ?_ (hZ U hu hn s)
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.val,⟨x.property,hx⟩,rfl⟩
    obtain ⟨V,hv,hn,hgood⟩ := step Z hirr hd'
    obtain ⟨_,x,⟨hx,hc⟩,_⟩ := (hd' V hv hn).nonempty
    exact (hx (hgood x hc)).elim
  · change ¬ ∀ s, s ∈ closure (pt '' B) at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    refine ⟨(closure (pt '' B))ᶜ, isClosed_closure.isOpen_compl, ⟨s,hs⟩, ?_⟩
    intro x hx
    by_contra hn
    exact hx (subset_closure ⟨x,hn,rfl⟩)

end Q473Plus.Cad
