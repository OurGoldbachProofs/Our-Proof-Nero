import PrepColourBase

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.CHStage E949.Enc
open scoped FirstOrder
namespace E949.Prep.Colour
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)

theorem pair_small (x y : M) : CardLeM (pairM x y) (omegaM M) := by
  apply cardLeM_trans _ (cardLeM_union inf (CH.countable_singleton x) (CH.countable_singleton y))
  apply cardLeM_of_subM
  exact fun z hz => by simpa only [mem_unionM,mem_pairM,or_self] using hz

variable (height : M → M) {f : M → M} (hf : DefFn1 M f)
    (g w : M → M → M)

theorem palette_small {x : M} (hx : height x ∈ₘ ω₁) (y : M) :
    CardLeM (palette height hf g w x y) (omegaM M) :=
  cardLeM_union inf (cardLeM_union inf (pair_small _ _) (pair_small _ _))
    (table_small height hf hx y)

theorem palette_sub {x y : M} (hx : height x ∈ₘ ω₁) (hg : g x y ∈ₘ ω₁) (hw : w x y ∈ₘ ω₁)
    (range : ∀ i, i ∈ₘ ω₁ → f (opairM i (opairM x y)) ∈ₘ ω₁) :
    palette height hf g w x y ⊆ₘ ω₁ := by
  intro z hz
  rcases mem_unionM.mp hz with h|h
  · rcases mem_unionM.mp h with h|h
    · rcases mem_pairM.mp h with rfl|rfl <;> exact hx
    · rcases mem_pairM.mp h with rfl|rfl
      · exact hg
      · exact hw
  · obtain ⟨i,hi,rfl⟩ := (mem_table height hf).mp h
    exact range i ((succCardM_spec omegaM_isCardinal).1.1.1 _ hx _ hi)

theorem countable_rank {K : M}
    (hh : ∀ x, x ∈ₘ K → height x ∈ₘ ω₁)
    (hg : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → g x y ∈ₘ ω₁)
    (hw : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → w x y ∈ₘ ω₁)
    (range : ∀ i, i ∈ₘ ω₁ → ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → f (opairM i (opairM x y)) ∈ₘ ω₁)
    (x : M) (hx : x ∈ₘ K) (y : M) (hy : y ∈ₘ K) :
    rank height hf g w x y ∈ₘ ω₁ := by
  apply union_ord _ (cardLeM_union inf (palette_small height hf g w (hh _ hx) y)
    (palette_small height hf g w (hh _ hy) x))
  intro z hz
  rcases mem_unionM.mp hz with h|h
  · exact palette_sub height hf g w (hh x hx) (hg x hx y hy) (hw x hx y hy)
      (fun i hi => range i hi x hx y hy) z h
  · exact palette_sub height hf g w (hh y hy) (hg y hy x hx) (hw y hy x hx)
      (fun i hi => range i hi y hy x hx) z h

noncomputable def cover (x y z : M) : Prop :=
  z ∈ₘ (sUnionM (table height hf x y) ∪ₘ sUnionM (table height hf y x))

theorem symm_cover (x y z : M) (h : cover height hf x y z) : cover height hf y x z :=
  mem_unionM.mpr (mem_unionM.mp h).symm

theorem def_cover (hh : DefFn1 M height) : Def3 M (cover height hf) := by
  apply curry₃
  have a := (defFn1_fstM (M := M)).comp defFn1_fstM
  have b := (defFn1_fstM (M := M)).comp defFn1_sndM
  have left := (def_table height hf hh a b).comp defFn1_sUnionM
  have right := (def_table height hf hh b a).comp defFn1_sUnionM
  exact comp₂ Def2.mem defFn1_sndM (left.comp2 right defFn2_unionM)

theorem covered {x m : M} (hm : m ∈ₘ height x) (y z : M)
    (hz : z ∈ₘ f (opairM m (opairM x y))) : cover height hf x y z :=
  mem_unionM.mpr (Or.inl (mem_sUnionM.mpr ⟨_,(mem_table height hf).mpr ⟨m,hm,rfl⟩,hz⟩))

theorem count_cover {K : M}
    (hh : ∀ x, x ∈ₘ K → height x ∈ₘ ω₁)
    (range : ∀ i, i ∈ₘ ω₁ → ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K →
      CardLeM (f (opairM i (opairM x y))) (omegaM M))
    (x : M) (hx : x ∈ₘ K) (y : M) (hy : y ∈ₘ K) :
    ∃ B, CardLeM B (omegaM M) ∧ ∀ z, z ∈ₘ K → cover height hf x y z → z ∈ₘ B := by
  have bound : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K →
      CardLeM (sUnionM (table height hf x y)) (omegaM M) := by
    intro a ha b hb
    apply cardLeM_sUnion inf (table_small height hf (hh a ha) b)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (mem_table height hf).mp hz
    exact range i ((succCardM_spec omegaM_isCardinal).1.1.1 _ (hh a ha) _ hi) a ha b hb
  exact ⟨_,cardLeM_union inf (bound x hx y hy) (bound y hy x hx),fun _ _ h => h⟩

#print axioms countable_rank
#print axioms count_cover
end E949.Prep.Colour
