import Q473Plus.Volume.Frames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R S : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, CommRing (S i)] [∀ i, Algebra ℂ (S i)]
    {T V : O → Type}
    [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    [∀ o, CommRing (V o)] [∀ o, Algebra ℂ (V o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o)
    (H : ∀ o, S (left o) →ₐ[ℂ] V o)
    (K : ∀ o, S (right o) →ₐ[ℂ] V o)
    (f : ∀ i, R i →ₐ[ℂ] S i) (g : ∀ o, T o →ₐ[ℂ] V o)
    (hF : ∀ o z, H o (f (left o) z) = g o (F o z))
    (hG : ∀ o z, K o (f (right o) z) = g o (G o z))

def pullUnits (a : ∀ o, (T o)ˣ) (o : O) : (V o)ˣ :=
  Units.map (g o).toMonoidHom (a o)

include hF hG in
theorem pull_global_generation (l a u : ∀ o, (T o)ˣ) (q : ℕ)
    (gen : ∀ i (P : Ideal (R i)), P.IsPrime → ∀ t ≤ q,
      ∃ s : frameSections left right F G (twistFrame l a u t), s.val i ∉ P)
    (i : I) (P : Ideal (S i)) (hP : P.IsPrime) (t : ℕ) (ht : t ≤ q) :
    ∃ s : frameSections left right H K
      (twistFrame (pullUnits g l) (pullUnits g a) (pullUnits g u) t), s.val i ∉ P := by
  obtain ⟨s, hs⟩ := gen i _ (hP.comap (f i).toRingHom) t ht
  refine ⟨⟨fun j => f j (s.val j), ?_⟩, hs⟩
  intro o
  rw [hF, hG, s.property o, map_mul]
  have h : Units.map (g o).toMonoidHom (twistFrame l a u t o) =
      twistFrame (pullUnits g l) (pullUnits g a) (pullUnits g u) t o := by
    simp only [twistFrame, pullUnits, map_mul, map_inv, map_pow]
  rw [← h]
  rfl

end Q473Plus.Volume.Cartier
