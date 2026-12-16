import Q484.Smooth.GlobalSymbol

namespace Q484.Smooth
open Q484.Compression
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N : ℕ} [NeZero N]

private theorem slot_inj (c : ↥(allSelections α (β × Fin d))) :
    Function.Injective (fun i : ↥c.val => i.val.1) := by
  rintro ⟨⟨a,b⟩, hb⟩ ⟨⟨a',b'⟩, hb'⟩ h
  change a = a' at h
  subst a'
  have he := (mem_allSelections _).mp c.property a b b' hb hb'
  subst b'
  rfl

def coordinateSelection (c : ↥(allSelections α (β × Fin d))) (v : ↥c.val → Fin d) :
    ↥(allSelections α (β × Fin d)) := by
  let f : ↥c.val ↪ α × (β × Fin d) :=
    ⟨fun i => (i.val.1, i.val.2.1, v i), fun _ _ h => slot_inj c (Prod.mk.inj h).1⟩
  refine ⟨Finset.univ.map f, (mem_allSelections _).mpr ?_⟩
  intro a b b' hb hb'
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hb
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hb'
  have hij : i = j := slot_inj c ((congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm)
  subst j
  exact congrArg Prod.snd (hi.symm.trans hj)

variable (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)

/-- Equation (3.3). For each source selection vary only the coordinate
indices, preserving all selected register pairs. -/
def globalRelabel (b : ↥(allSelections α (β × Fin d))) : ZMod N :=
  ∑ c : ↥(allSelections α (β × Fin d)), ∑ v : ↥c.val → Fin d,
    if coordinateSelection c v = b then
      ((κ : ZMod N) * (↑κ⁻¹ : ZMod N) ^ c.val.card * l c) *
        ∏ i : ↥c.val, g (v i) i.val.2.2
    else 0

set_option maxHeartbeats 1600000 in
theorem globalResidue_relabel (y y' : α × β → Fin d → ZMod N)
    (h : ∀ r j, ∑ i, y' r i * g i j = (κ : ZMod N) * y r j) :
    globalResidue (globalRelabel κ g l) y' = (κ : ZMod N) * globalResidue l y := by
  unfold globalResidue globalRelabel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let a := (κ : ZMod N) * (↑κ⁻¹ : ZMod N) ^ c.val.card * l c
  have hv (v : ↥c.val → Fin d) :
      (∏ i ∈ (coordinateSelection c v).val, y' (i.1,i.2.1) i.2.2) *
        (a * ∏ i : ↥c.val, g (v i) i.val.2.2) =
      a * ∏ i : ↥c.val, (y' (i.val.1,i.val.2.1) (v i) * g (v i) i.val.2.2) := by
    unfold coordinateSelection
    rw [Finset.prod_map, Finset.prod_mul_distrib, mul_left_comm]
    rfl
  refine (Finset.sum_congr rfl (fun v _ => hv v)).trans ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : ↥c.val) (j : Fin d) =>
    y' (i.val.1,i.val.2.1) j * g j i.val.2.2)]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hp : (∏ i : ↥c.val, y (i.val.1,i.val.2.1) i.val.2.2) =
      ∏ i ∈ c.val, y (i.1,i.2.1) i.2.2 :=
    Finset.prod_attach c.val (fun i => y (i.1,i.2.1) i.2.2)
  rw [hp]
  have hk : (↑κ⁻¹ : ZMod N) ^ c.val.card * (κ : ZMod N) ^ c.val.card = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  unfold a
  calc
    _ = ((↑κ⁻¹ : ZMod N) ^ c.val.card * (κ : ZMod N) ^ c.val.card) *
        ((κ : ZMod N) * ((∏ i ∈ c.val, y (i.1,i.2.1) i.2.2) * l c)) := by ring
    _ = _ := by rw [hk, one_mul]

theorem globalResidue_relabel_pow {K : Type*} [Monoid K] (ζ : K) (hζ : ζ ^ N = 1)
    (y y' : α × β → Fin d → ZMod N)
    (h : ∀ r j, ∑ i, y' r i * g i j = (κ : ZMod N) * y r j) :
    ζ ^ (globalResidue (globalRelabel κ g l) y').val =
      (ζ ^ (κ : ZMod N).val) ^ (globalResidue l y).val := by
  rw [globalResidue_relabel κ g l y y' h, ZMod.val_mul, ← pow_mul]
  have he (n : ℕ) : ζ ^ (n % N) = ζ ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hζ, one_pow, mul_one]
  exact he _

end
end Q484.Smooth
