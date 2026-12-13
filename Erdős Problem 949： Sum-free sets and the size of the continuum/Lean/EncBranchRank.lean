import EncBranch
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

theorem lowAt_rank {ι κ : Type} [Fintype κ] (lab : ι → M) (inj : Function.Injective lab)
    (φ : ι → κ) (hinj : Function.Injective φ)
    (bot : ord ⊥ = emptyM M) (lt : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (D : Finset ι) {d : M} (rep : ∀ x : M, x ∈ₘ d ↔ ∃ i ∈ D, lab i = x)
    (H : M → M) (P : M → M → M) (ht : κ → α) (pair : κ → κ → α)
    (hh : ∀ i, H (lab i) = ord (ht (φ i))) (hp : ∀ i j, P (lab i) (lab j) = ord (pair (φ i) (φ j)))
    (t : α) :
    LowAt (ord t) d H P ↔ rank ht pair (D.image φ) < t := by
  have quant : ∀ Q : M → Prop, (∀ x : M, x ∈ₘ d → Q x) ↔ ∀ i ∈ D, Q (lab i) := by
    intro Q
    simp only [rep]
    exact ⟨fun h i hi => h _ ⟨i,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩
  simp only [LowAt,quant,hh,hp,inj.eq_iff,← bot,lt]
  constructor
  · rintro ⟨hb,h⟩
    unfold rank
    refine sup_lt_iff.mpr ⟨(Finset.sup_lt_iff hb).mpr ?_, (Finset.sup_lt_iff hb).mpr ?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (h j hj).1
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      apply (Finset.sup_lt_iff hb).mpr
      intro k hk
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
      split
      · exact hb
      · rename_i ne
        exact (h j hj).2 u hu (fun e => ne (congrArg φ e))
  · intro h
    refine ⟨lt_of_le_of_lt bot_le h,?_⟩
    intro i hi
    have h1 := Finset.mem_image_of_mem φ hi
    refine ⟨lt_of_le_of_lt (ht_le_rank ht pair h1) h,?_⟩
    intro j hj ne
    unfold rank at h
    have h2 := Finset.mem_image_of_mem φ hj
    have b := lt_of_le_of_lt (Finset.le_sup (f := fun x => (D.image φ).sup fun y =>
      if x = y then (⊥ : α) else pair x y) h1) (sup_lt_iff.mp h).2
    have c := lt_of_le_of_lt (Finset.le_sup (f := fun y => if φ i = y then (⊥ : α) else pair (φ i) y) h2) b
    simpa [hinj.ne ne] using c

#print axioms lowAt_rank
end E949.Enc
