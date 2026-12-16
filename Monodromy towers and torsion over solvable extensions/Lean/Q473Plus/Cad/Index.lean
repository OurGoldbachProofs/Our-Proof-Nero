import Mathlib

open Filter

namespace Q473Plus.Cad

variable {G : Type*} [Group G]

/-- The geometric subgroup sees every arithmetic sheet. -/
theorem geometric_sheets (D H : Subgroup G)
    (hs : ∀ x : G, ∃ y ∈ H, y⁻¹ * x ∈ D) :
    Function.Surjective (fun d : D => (QuotientGroup.mk (d : G) : G ⧸ H)) := by
  intro q
  obtain ⟨y, hy, hd⟩ := hs q.out⁻¹
  refine ⟨⟨(y⁻¹ * q.out⁻¹)⁻¹, D.inv_mem hd⟩, ?_⟩
  symm
  refine (QuotientGroup.out_eq' q).symm.trans ?_
  apply QuotientGroup.eq.mpr
  change q.out⁻¹ * (y⁻¹ * q.out⁻¹)⁻¹ ∈ H
  simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_left] using hy

/-- An infinite-index limit forces unbounded geometric indices. The
proof separates arbitrarily many distinct cosets simultaneously. -/
theorem geometric_index_growth (D H : Subgroup G)
    (hs : ∀ x : G, ∃ y ∈ H, y⁻¹ * x ∈ D) (hi : H.index = 0)
    (T : ℕ → Subgroup G) (hm : Antitone T)
    (he : ∀ x, (∀ j, x ∈ T j) → x ∈ H)
    [∀ j, ((T j).comap D.subtype).FiniteIndex] :
    Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop := by
  classical
  haveI : Infinite (G ⧸ H) := by
    by_contra! h
    haveI : Finite (G ⧸ H) := h
    exact (Nat.card_pos (α := G ⧸ H)).ne' hi
  choose v hv using geometric_sheets D H hs
  apply tendsto_atTop.2
  intro n
  let a : Fin n → G ⧸ H := fun i => Infinite.natEmbedding (G ⧸ H) i.val
  have ha : Function.Injective a :=
    fun _ _ h => Fin.ext ((Infinite.natEmbedding (G ⧸ H)).injective h)
  have sep : ∀ i k : Fin n, ∀ᶠ j in atTop,
      (QuotientGroup.mk (v (a i)) : D ⧸ (T j).comap D.subtype) =
        QuotientGroup.mk (v (a k)) → i = k := by
    intro i k
    by_cases h : i = k
    · exact Eventually.of_forall fun _ _ => h
    have hne : ((v (a i) : G)⁻¹ * (v (a k) : G)) ∉ H := by
      intro hx
      apply h
      apply ha
      rw [← hv (a i), ← hv (a k)]
      exact QuotientGroup.eq.mpr hx
    obtain ⟨b, hb⟩ := not_forall.mp (mt (he _) hne)
    filter_upwards [eventually_ge_atTop b] with j hj hq
    have hmem : (v (a i))⁻¹ * v (a k) ∈ (T j).comap D.subtype :=
      QuotientGroup.eq.mp hq
    exact False.elim (hb (hm hj hmem))
  have allsep := eventually_all.mpr fun i => eventually_all.mpr (sep i)
  filter_upwards [allsep] with j hj
  let f : Fin n → D ⧸ (T j).comap D.subtype := fun i => QuotientGroup.mk (v (a i))
  have hinj : Function.Injective f := fun i k => hj i k
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at hcard
  exact hcard

end Q473Plus.Cad
