import Q473Plus.Volume.Frames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)

def liftsAt (i : I) (x : R i) : Prop :=
  ∃ n : ℕ, ∃ s : ∀ j, R j, s i = x ∧
    ∀ o, F o (s (left o)) = (↑(a o) : T o) ^ n * G o (s (right o))

theorem lift_standard_chart (i : I)
    (z : frameSections left right F G a) (hz : z.val i = 1)
    (generates : Algebra.adjoin ℂ (Set.range
      (fun s : frameSections left right F G a => s.val i)) = ⊤)
    (x : R i) : liftsAt left right F G a i x := by
  have hx : x ∈ Algebra.adjoin ℂ (Set.range
      (fun s : frameSections left right F G a => s.val i)) := by
    rw [generates]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact ⟨1, s.val, rfl, fun o => by rw [pow_one]; exact s.property o⟩
  | algebraMap c =>
    refine ⟨0, fun j => algebraMap ℂ (R j) c, rfl, ?_⟩
    intro o
    simp
  | mul x y _ _ hx hy =>
    obtain ⟨m, s, hs, h⟩ := hx
    obtain ⟨n, t, ht, h'⟩ := hy
    refine ⟨m+n, fun j => s j * t j, by simp only [hs, ht], ?_⟩
    intro o
    rw [map_mul, h, h', map_mul, pow_add]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨m, s, hs, h⟩ := hx
    obtain ⟨n, t, ht, h'⟩ := hy
    refine ⟨m+n, fun j => s j * z.val j ^ n + t j * z.val j ^ m,
      by simp [hs, ht, hz], ?_⟩
    intro o
    simp only [map_add, map_mul, map_pow, h o, h' o, z.property o, mul_pow, pow_add]
    ring

end Q473Plus.Volume.Cartier
