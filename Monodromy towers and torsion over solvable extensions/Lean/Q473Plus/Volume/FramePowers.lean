import Q473Plus.Volume.FrameAtlas

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o)
    (l a u : ∀ o, (T o)ˣ) (i : I) (P : Ideal (R i)) [P.IsPrime]

/-- At a fixed point, multiply local representatives nonzero at that
point. The two line-bundle degrees add separately. -/
theorem frame_generated_powers (q : ℕ)
    (gen : ∀ t ≤ q, ∃ s : frameSections left right F G (twistFrame l a u t),
      s.val i ∉ P) (k j : ℕ) (hj : j ≤ k * q) :
    ∃ s : frameSections left right F G
        (twistFrame (fun o => l o ^ k) (fun o => a o ^ k) u j), s.val i ∉ P := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    refine ⟨⟨fun _ => 1, ?_⟩, ?_⟩
    · intro o
      simp [twistFrame]
    · exact Ideal.IsPrime.one_notMem inferInstance
  | succ k ih =>
    rw [Nat.succ_mul] at hj
    obtain ⟨s, hs⟩ := ih (j - q) (by omega)
    obtain ⟨t, ht⟩ := gen (min j q) (min_le_right _ _)
    refine ⟨⟨fun h => s.val h * t.val h, ?_⟩, ?_⟩
    · intro o
      have hpow : twistFrame (fun h => l h ^ (k+1)) (fun h => a h ^ (k+1)) u j o =
          twistFrame (fun h => l h ^ k) (fun h => a h ^ k) u (j-q) o *
          twistFrame l a u (min j q) o := by
        unfold twistFrame
        have hu : u o ^ j = u o ^ (j-q) * u o ^ min j q := by
          rw [← pow_add, show j-q + min j q = j by omega]
        dsimp only
        rw [hu, pow_succ, pow_succ, mul_inv_rev]
        ac_rfl
      rw [map_mul, s.property o, t.property o, hpow, Units.val_mul, map_mul]
      ac_rfl
    · exact fun h => ((Ideal.IsPrime.mem_or_mem (inferInstance : P.IsPrime) h).elim hs ht)

variable [∀ o, IsDomain (T o)]

/-- The finite list of globally generated twists constructs the
boundary atlas simultaneously for each divisible degree. -/
noncomputable def generatedAtlas (q k : ℕ) (x : ∀ i, R i)
    (hne : ∀ o, F o (x (left o)) ≠ 0)
    (heq : ∀ o, F o (x (left o)) = ↑(u o) * G o (x (right o)))
    (gen : ∀ i (P : Ideal (R i)), P.IsPrime → ∀ t ≤ q,
      ∃ s : frameSections left right F G (twistFrame l a u t), s.val i ∉ P) :
    BoundaryAtlas (frameEval left right F G (fun o => l o ^ k)) x (k*q) := by
  refine boundaryOfFrames left right F G (fun o => l o ^ k) (fun o => a o ^ k)
    u x (k*q) hne heq ?_
  intro j hj h p hp
  let π := Ideal.Quotient.mk (Ideal.span ({x h} : Set (R h)))
  have hprime : (p.comap π).IsPrime := hp.1.comap π
  exact frame_generated_powers left right F G l a u h (p.comap π) q
    (gen h _ hprime) k j hj.le

end Q473Plus.Volume.Cartier
