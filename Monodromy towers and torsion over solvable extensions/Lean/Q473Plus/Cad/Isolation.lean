import Q473Plus.Cad.ProP
import Q473Plus.Cad.Frattini

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {K P : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]
  [∀ k, Group (P k)] [∀ k, Finite (P k)]

/-- An open topologically finitely generated pro-p subgroup inside H
isolates H in the finite congruence coordinates. -/
theorem open_isolated {p : ℕ} [Fact p.Prime] (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hc : ∀ j, IsClosed ((π j).ker : Set G))
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (H U : Subgroup G) (hu : IsOpen (U : Set G)) (huh : U ≤ H)
    (S : Finset U) (hd : Dense (Subgroup.closure (S : Set U) : Set U))
    (ρ : ∀ j, U →* P j) (hp : ∀ j, IsPGroup p (P j))
    (hsur : ∀ j, Function.Surjective (ρ j))
    (ho : ∀ j y, IsOpen {x | ρ j x = y})
    (ha : Antitone fun j => (ρ j).ker)
    (hcl : ∀ j, IsClosed ((ρ j).ker : Set U))
    (hsep : ∀ x, (∀ j, ρ j x = 1) → x = 1) :
    ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H := by
  have huc := U.isClosed_of_isOpen hu
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp huc.isCompact
  obtain ⟨D, hD, hg⟩ := prime_generator_test (p := p) S hd
    (proper_in_prime_index ρ hp hsur ho ha hcl hsep)
  have hdo : IsOpen (D.map U.subtype : Set G) := hu.isOpenMap_subtype_val _ hD
  have hdu : D.map U.subtype ≤ U := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  apply congruence_isolation π hm hc hs H U (D.map U.subtype) huc huh hdo hdu
  intro J hj hju hl
  have he : J.comap U.subtype = ⊤ := by
    apply hg _ (hj.preimage continuous_subtype_val)
    intro x
    obtain ⟨y, hy, hyx⟩ := hl x x.property
    refine ⟨⟨y, hju hy⟩, hy, ?_⟩
    obtain ⟨a, haD, he⟩ := hyx
    have he' : a = (⟨y, hju hy⟩ : U)⁻¹ * x := Subtype.ext he
    rwa [← he']
  apply le_antisymm hju
  intro x hx
  have hx' : (⟨x, hx⟩ : U) ∈ J.comap U.subtype := by
    rw [he]
    exact Subgroup.mem_top _
  exact hx'

end Q473Plus.Cad
