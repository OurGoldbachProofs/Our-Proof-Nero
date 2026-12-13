import GapsFixedPattern
namespace Gaps.Fixed
variable {k : ℕ} {a b c d : Bool} {p q : Fin k} {π : Equiv.Perm (Fin k)}

theorem orient_twice (a : Bool) (i : Fin k) : orient a (orient a i) = i := by
  cases a <;> simp [orient]

private theorem peak (h : Pattern a b p π) (i : Fin k) (ne : i ≠ orient a p) :
    π i < π (orient a p) := by
  have ni : orient a i ≠ p := by
    intro e
    exact ne ((orient_twice a i).symm.trans (congrArg _ e))
  simpa only [orient_twice] using h.1 _ ni

private theorem opposite (h : Pattern false b p π) (g : Pattern true d q π)
    (hp : 0 < p.val) (hq : 0 < q.val) : False := by
  have e : p = q.rev := by
    by_contra ne
    exact lt_asymm (peak h _ (Ne.symm ne)) (peak g _ ne)
  let z : Fin k := ⟨0,by omega⟩
  have pr : p < z.rev := by
    rw [e]
    simp [Fin.lt_def, Fin.rev, z]
    omega
  have qr : q < z.rev := by
    have eq := congrArg Fin.val e
    simp [Fin.lt_def, Fin.rev, z] at eq ⊢
    omega
  have l := h.2.1 z z.rev hp pr
  have r := g.2.1 z z.rev hq qr
  simp only [orient, Bool.false_eq_true, ↓reduceIte, Fin.rev_rev] at l r
  exact lt_asymm l r

theorem pattern_unique (h : Pattern a b p π) (g : Pattern c d q π)
    (hp : 0 < p.val) (hq : 0 < q.val)
    (hb : b = true → 1 < p.val) (hd : d = true → 1 < q.val) :
    a = c ∧ b = d ∧ p = q := by
  have ac : a = c := by
    cases a <;> cases c
    · rfl
    · exact (opposite h g hp hq).elim
    · exact (opposite g h hq hp).elim
    · rfl
  subst c
  have pq : p = q := by
    by_contra ne
    exact lt_asymm (h.1 q (Ne.symm ne)) (g.1 p ne)
  subst q
  refine ⟨rfl,?_,rfl⟩
  by_contra bd
  have one : 1 < p.val := by
    cases b <;> cases d <;> simp_all
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have u := h.2.2 i j (by exact Nat.zero_lt_one) one
  have v := g.2.2 i j (by exact Nat.zero_lt_one) one
  cases b <;> cases d <;> simp at bd u v
  · exact lt_asymm u v
  · exact lt_asymm u v

theorem count (hk : 3 ≤ k) (S : Finset (Equiv.Perm (Fin k)))
    (h : ∀ (rev dec : Bool) (p : Fin k), 0 < p.val → ∃ π ∈ S, Pattern rev dec p π) :
    4*k-6 ≤ S.card := by
  let T := Fin (k-1) ⊕ Fin (k-2)
  let tag : T → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let pos : T → Fin k := Sum.elim (fun i => ⟨i.val+1, by omega⟩)
    (fun i => ⟨i.val+2, by omega⟩)
  have hp : ∀ t : T, 0 < (pos t).val := by
    rintro (i|i) <;> simp [pos]
  have hd : ∀ t : T, tag t = true → 1 < (pos t).val := by
    rintro (i|i) <;> simp [tag,pos] <;> omega
  have hex : ∀ x : Bool × T, ∃ π : ↥S, Pattern x.1 (tag x.2) (pos x.2) π.val := by
    intro x
    obtain ⟨π,hπ,pr⟩ := h x.1 (tag x.2) (pos x.2) (hp _)
    exact ⟨⟨π,hπ⟩,pr⟩
  choose f hf using hex
  have inj : Function.Injective f := by
    rintro ⟨a,t⟩ ⟨c,u⟩ e
    have g := hf (a,t)
    rw [e] at g
    obtain ⟨ac,tu,eq⟩ := pattern_unique g (hf (c,u)) (hp t) (hp u) (hd t) (hd u)
    refine Prod.ext ac ?_
    change t = u
    cases t <;> cases u <;> simp [tag,pos, Fin.ext_iff] at tu eq
    · exact congrArg Sum.inl (Fin.ext eq)
    · exact congrArg Sum.inr (Fin.ext eq)
  have le := Fintype.card_le_of_injective f inj
  simp [T] at le
  omega

#print axioms count
end Gaps.Fixed
