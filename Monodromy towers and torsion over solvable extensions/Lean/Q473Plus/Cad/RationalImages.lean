import Q473Plus.Cad.Sections
import Q473Plus.Cad.OpenImages

open Filter Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

theorem rational_images {X : Type*} (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hker : Antitone (fun j => (π j).ker))
    (isolated : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index ≠ 0 →
      ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x g, ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (Z : ℕ → Set X) (hz : Monotone Z)
    (S : Finset G) (hS : Dense (Subgroup.closure (S : Set G) : Set G))
    (geometric : ∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ j n, ∀ x, L x ≤ T j → x ∈ Z n) :
    ∃ n, (∀ x ∉ Z n, IsOpen (L x : Set G) ∧ (L x).index ≤ n) ∧
      (L '' (Z n)ᶜ).Finite := by
  have h : ∃ n, ∀ x ∉ Z n, (L x).index ≠ 0 ∧ (L x).index ≤ n := by
    by_contra! hh
    choose x hx hi using hh
    have he (i : ℕ) : (L (x i)).index = 0 ∨ i < (L (x i)).index :=
      or_iff_not_imp_left.mpr (hi i)
    obtain ⟨φ,T,hφ,hm,hc',hfin,hlift,hs',hg⟩ := section_tower π hf hker
      isolated D hd (fun i => L (x i)) (fun i => hc (x i)) he (fun i => hs (x i))
    obtain ⟨j,n,hn⟩ := geometric T hm hc' hfin hs' hg
    obtain ⟨i,hi',hl⟩ := ((eventually_ge_atTop n).and (hlift j)).exists
    exact hx _ (hz (hi'.trans (hφ.id_le i)) (hn _ hl))
  obtain ⟨n, hn⟩ := h
  have ho (x) (hx : x ∉ Z n) : IsOpen (L x : Set G) := by
    haveI : (L x).FiniteIndex := ⟨(hn x hx).1⟩
    exact (L x).isOpen_of_isClosed_of_finiteIndex (hc x)
  refine ⟨n, fun x hx => ⟨ho x hx, (hn x hx).2⟩, ?_⟩
  apply ((Set.finite_Icc 1 n).biUnion
    (fun i hi => finite_open_of_index S hS i (Nat.ne_of_gt hi.1))).subset
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨(L x).index, mem_iUnion.mpr
    ⟨⟨Nat.pos_of_ne_zero (hn x hx).1, (hn x hx).2⟩, ho x hx, rfl⟩⟩

end Q473Plus.Cad
