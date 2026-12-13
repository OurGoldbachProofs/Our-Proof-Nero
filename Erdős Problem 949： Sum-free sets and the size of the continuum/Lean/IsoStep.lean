import Internal949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

def RawStep (U zero i₁ i₂ : N) (add : N → N → N) (Q : N → N → Prop) (i H K : N) : Prop :=
  H ⊆ₘ K ∧ zero ∈ₘ K ∧
  (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → add x y ∈ₘ K) ∧
  (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ U → Q x y → y ∈ₘ K) ∧
  (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → (fstM x = fstM y ∨ sndM x = sndM y) → x = y) ∧
  (∃ x, x ∈ₘ K ∧ fstM x = (i₁ ⬝ₘ i)) ∧
  (∃ y, y ∈ₘ K ∧ sndM y = (i₂ ⬝ₘ i)) ∧
  (∀ μ, IsInfCardinalM μ → CardLeM H μ → CardLeM K μ)

private theorem eqFn {f g : N → N} (hf : DefFn1 N f) (hg : DefFn1 N g) :
    Def2 N (fun x y => f x = g y) := by
  apply (Def2.ex_of_def3 ((Def3.of_def2_02 hf).and (Def3.of_def2_12 hg))).iff_of_equiv
  intro x y
  constructor
  · rintro ⟨_,h,k⟩; exact h.trans k.symm
  · intro h; exact ⟨_,h,rfl⟩

private theorem projection {f : N → N} (hf : DefFn1 N f) (j : N) :
    Def2 N (fun i K => ∃ x, x ∈ₘ K ∧ f x = (j ⬝ₘ i)) :=
  Def2.ex_of_def3 ((Def3.of_def2_12 Def2.mem.swap).and
    (Def3.of_def2_02 (eqFn hf (DefFn2.fix_left defFn2_appM j)).swap))

private theorem addMem {add : N → N → N} (ha : DefFn2 N add) :
    Def3 N (fun K x y => add x y ∈ₘ K) := by
  have h : Definable N (k := 4) (fun xs => add (xs 1) (xs 2) = xs 3 ∧ xs 3 ∈ₘ xs 0) :=
    (Definable.reindex (g := (![1,2,3] : Fin 3 → Fin 4)) ha).and (Definable.mem 3 0)
  exact (Definable.ex h).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨z,hz,hm⟩
      change add (xs 1) (xs 2) = z at hz
      change z ∈ₘ xs 0 at hm
      exact hz.symm ▸ hm
    · intro h; exact ⟨_,rfl,h⟩

theorem defRawStep (U zero i₁ i₂ : N) {add : N → N → N} {Q : N → N → Prop}
    (ha : DefFn2 N add) (hq : Def2 N Q) : Def3 N (RawStep U zero i₁ i₂ add Q) := by
  have hx : Def2 N (fun K x => x ∈ₘ K) := Def2.mem.swap
  have hy := Def3.of_def2_02 hx
  have hsum := Def1.all_of_def2 (hx.imp (Def2.all_of_def3 (hy.imp (addMem ha))))
  have hscale := Def1.all_of_def2 (hx.imp (Def2.all_of_def3
    ((Def3.of_def1_2 (Def1.mem_const U)).imp ((Def3.of_def2_12 hq).imp hy))))
  have hproj := (eqFn (N := N) defFn1_fstM defFn1_fstM).or
    (eqFn defFn1_sndM defFn1_sndM)
  have hinj := Def1.all_of_def2 (hx.imp (Def2.all_of_def3
    (hy.imp (Def3.of_def2_12 (hproj.imp Def2.eq)))))
  have hinf : Def1 N (IsInfCardinalM (M := N)) :=
    def1_isCardinalM.and (Def1.of_def2_left (omegaM N) def2_subM)
  have hbound := Def2.all_of_def3 ((Def3.of_def1_2 hinf).imp
    ((Def3.of_def2_02 def2_cardLeM).imp (Def3.of_def2_12 def2_cardLeM)))
  exact (Def3.of_def2_12 def2_subM).and ((Def3.of_def1_2 (Def1.const_mem zero)).and
    ((Def3.of_def1_2 hsum).and ((Def3.of_def1_2 hscale).and ((Def3.of_def1_2 hinj).and
    ((Def3.of_def2_02 (projection defFn1_fstM i₁)).and
    ((Def3.of_def2_02 (projection defFn1_sndM i₂)).and (Def3.of_def2_12 hbound)))))))

#print axioms defRawStep
end E949.Iso
