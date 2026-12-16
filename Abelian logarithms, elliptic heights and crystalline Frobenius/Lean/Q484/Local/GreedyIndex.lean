import Q484.Local.Blocks

namespace Q484.Local
open Finset

variable {I : Type*}

def greedyWidth (R : Finset I) (blocks : Finset (Finset I)) :
    ↥blocks ⊕ ↥R → ℕ
  | .inl B => B.val.card
  | .inr _ => 1

private noncomputable def greedyRead (R : Finset I) (blocks : Finset (Finset I)) :
    (Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g)) → I
  | ⟨.inl B, i⟩ => ((Finset.equivFin B.val).symm i).val
  | ⟨.inr y, _⟩ => y.val

variable [AddCommGroup I] [Fintype I] [DecidableEq I]

theorem greedyIndex (S : Finset I) (hs : S.Nonempty) (d : ℕ) :
    ∃ (R : Finset I) (blocks : Finset (Finset I))
      (idx : I ≃ Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g)),
      R.card * d < Fintype.card I ∧
      (∀ y : ↥R, ∀ i, idx.symm ⟨.inr y, i⟩ = y.val) ∧
      ∀ B : ↥blocks, S.card ≤ B.val.card * d ∧ B.val.card ≤ S.card ∧
        ∃ (x : I) (emb : Fin B.val.card ↪ ↥S), ∀ i,
          idx.symm ⟨.inl B, i⟩ ∈ B.val ∧ x + (emb i).val = idx.symm ⟨.inl B, i⟩ := by
  classical
  obtain ⟨R, blocks, _, hr, cov, prop, disj⟩ := greedy_translate_partition S hs d univ
  have mem (B : ↥blocks) (i : Fin B.val.card) :
      greedyRead R blocks ⟨.inl B,i⟩ ∈ B.val :=
    ((Finset.equivFin B.val).symm i).property
  have inj : Function.Injective (greedyRead R blocks) := by
    rintro ⟨B | y,i⟩ ⟨C | z,j⟩ eq
    · have same : B = C := by
        by_contra h
        have hd := disj B.val B.property C.val C.property (fun e => h (Subtype.ext e))
        exact disjoint_left.mp hd (mem B i) (eq.symm ▸ mem C j)
      subst C
      have ij : i = j := (Finset.equivFin B.val).symm.injective (Subtype.ext eq)
      subst j
      rfl
    · have hm := mem B i
      rw [eq] at hm
      exact (disjoint_left.mp (prop B.val B.property).2.1 hm z.property).elim
    · have hm := mem C j
      rw [← eq] at hm
      exact (disjoint_left.mp (prop C.val C.property).2.1 hm y.property).elim
    · have yz : y = z := Subtype.ext eq
      subst z
      have ij : i = j := Subsingleton.elim (α := Fin 1) i j
      subst j
      rfl
  have sur : Function.Surjective (greedyRead R blocks) := by
    intro y
    rcases cov y (mem_univ y) with hy | ⟨B,hB,hy⟩
    · exact ⟨⟨.inr ⟨y,hy⟩, (0 : Fin 1)⟩, rfl⟩
    · refine ⟨⟨.inl ⟨B,hB⟩, Finset.equivFin B ⟨y,hy⟩⟩, ?_⟩
      exact congrArg Subtype.val ((Finset.equivFin B).symm_apply_apply ⟨y,hy⟩)
  let read := Equiv.ofBijective (greedyRead R blocks) ⟨inj,sur⟩
  refine ⟨R, blocks, read.symm, hr, fun _ _ => rfl, ?_⟩
  intro B
  obtain ⟨_, _, hlo, hhi, x, hx⟩ := prop B.val B.property
  have sel (i : Fin B.val.card) : ∃ a : ↥S,
      x + a.val = greedyRead R blocks ⟨.inl B,i⟩ := by
    obtain ⟨a, ha, eq⟩ := hx _ (mem B i)
    exact ⟨⟨a,ha⟩,eq⟩
  choose emb he using sel
  have hi : Function.Injective emb := by
    intro i j h
    have e := (he i).symm.trans ((congrArg (fun a : ↥S => x + a.val) h).trans (he j))
    exact (Finset.equivFin B.val).symm.injective (Subtype.ext e)
  exact ⟨hlo, hhi, x, ⟨emb,hi⟩, fun i => ⟨mem B i, he i⟩⟩

theorem greedyIndexAll (S : Finset I) (hs : S.Nonempty) (d : ℕ) :
    ∃ (R : Finset I) (blocks : Finset (Finset I))
      (idx : I ≃ Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g)),
      R.card * d < Fintype.card I ∧
      (∀ B : ↥blocks, S.card ≤ B.val.card * d) ∧
      (∀ g, greedyWidth R blocks g ≤ S.card) ∧
      ∀ g, ∃ (x : I) (emb : Fin (greedyWidth R blocks g) ↪ ↥S),
        ∀ i, x + (emb i).val = idx.symm ⟨g,i⟩ := by
  obtain ⟨R, blocks, idx, hr, single, data⟩ := greedyIndex S hs d
  refine ⟨R, blocks, idx, hr, fun B => (data B).1, ?_, ?_⟩
  · rintro (B | y)
    · exact (data B).2.1
    · exact card_pos.mpr hs
  · rintro (B | y)
    · obtain ⟨x, emb, h⟩ := (data B).2.2
      exact ⟨x, emb, fun i => (h i).2⟩
    · obtain ⟨a, ha⟩ := hs
      let emb : Fin 1 ↪ ↥S := ⟨fun _ => ⟨a,ha⟩, fun _ _ _ => Subsingleton.elim _ _⟩
      refine ⟨y.val - a, emb, fun i => ?_⟩
      rw [single]
      exact sub_add_cancel _ _

end Q484.Local
