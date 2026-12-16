import Q484.Tensor.ProbeTriple

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

variable {X J : Type} {r : ℕ} (s : Finset X) (n : ℕ) (idx : ↥s ↪ Fin r)
  (P : ∀ R, J → FixedPorts r R)

theorem tripleJoin_sites (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (R : ℕ) (e : J ⊕ (Fin 3 × ProbeWire s n)) :
    (Sum.elim (P R) (triplePorts R s n idx) e).sites =
    (Sum.elim (P 0) (triplePorts 0 s n idx) e).sites := by
  cases e with
  | inl a => exact hs R a
  | inr a => rfl

theorem tripleJoin_dimensions (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (R : ℕ) (e : J ⊕ (Fin 3 × ProbeWire s n)) :
    (Sum.elim (P R) (triplePorts R s n idx) e).m =
    (Sum.elim (P 0) (triplePorts 0 s n idx) e).m := by
  cases e with
  | inl a => exact hm R a
  | inr a => rfl

theorem tripleJoin_nonempty (hn : ∀ a, (P 0 a).sites.Nonempty)
    (e : J ⊕ (Fin 3 × ProbeWire s n)) :
    (Sum.elim (P 0) (triplePorts 0 s n idx) e).sites.Nonempty := by
  cases e with
  | inl a => exact hn a
  | inr a => exact ⟨idx a.2.2.val.1, by simp [triplePorts]⟩

def tripleJoin_enum (R : ℕ) (e : J ⊕ (Fin 3 × ProbeWire s n)) :
    Fin (Sum.elim (P R) (triplePorts R s n idx) e).sites.card ≃
      ↥((Sum.elim (P R) (triplePorts R s n idx) e).sites) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

end
end Q484.Tensor
