import Q473Plus.Surface.AdelicBlocks
import Q473Plus.Surface.AdelicRestriction

namespace Q473Plus.Surface
open Q473Plus.Exact.Words
open scoped commutatorElement

variable {R S : Type*} [CommRing R] [CommRing S]

def upperEquiv (a b : R) : Space R ≃ₗ[R] Space R where
  toFun := upper a b
  invFun v := (v.1 - block a b v.2,v.2)
  left_inv v := by simp [upper]
  right_inv v := by simp [upper]
  map_add' v w := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [upper,block] <;> ring
  map_smul' c v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [upper,block] <;> ring

def lowerEquiv (a b : R) : Space R ≃ₗ[R] Space R where
  toFun := lower a b
  invFun v := (v.1,v.2 - block a b v.1)
  left_inv v := by simp [lower]
  right_inv v := by simp [lower]
  map_add' v w := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [lower,block] <;> ring
  map_smul' c v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [lower,block] <;> ring

theorem upper_pair (a b : R) (v w : Space R) :
    splitPair (upper a b v) (upper a b w) = splitPair v w := by
  simp [splitPair,upper,block,Fin.sum_univ_two]
  ring

theorem lower_pair (a b : R) (v w : Space R) :
    splitPair (lower a b v) (lower a b w) = splitPair v w := by
  simp [splitPair,lower,block,Fin.sum_univ_two]
  ring

theorem blocks_of_full {L : Type*} [Group L] [MulAction L (Space S)]
    (f : R →+* S) (sur : Function.Surjective f)
    (full : ∀ e : Space R ≃ₗ[R] Space R,
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : L, ∀ x, g • reducePair f x = reducePair f (e x)) :
    containsBlocks (⊤ : Subgroup L) S := by
  have lift (z : Space S) : ∃ v : Space R, reducePair f v = z := by
    choose u hu using fun i => sur (z.1 i)
    choose v hv using fun i => sur (z.2 i)
    exact ⟨(u,v),Prod.ext (funext hu) (funext hv)⟩
  constructor
  · intro a b
    obtain ⟨c,rfl⟩ := sur a
    obtain ⟨d,rfl⟩ := sur b
    obtain ⟨g,hg⟩ := full (upperEquiv c d) (upper_pair c d)
    refine ⟨g,Subgroup.mem_top _,?_⟩
    intro z
    obtain ⟨v,rfl⟩ := lift z
    rw [hg]
    change reducePair f (upper c d v) = _
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [reducePair,upper,block]
  · intro a b
    obtain ⟨c,rfl⟩ := sur a
    obtain ⟨d,rfl⟩ := sur b
    obtain ⟨g,hg⟩ := full (lowerEquiv c d) (lower_pair c d)
    refine ⟨g,Subgroup.mem_top _,?_⟩
    intro z
    obtain ⟨v,rfl⟩ := lift z
    rw [hg]
    change reducePair f (lower c d v) = _
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [reducePair,lower,block]

variable {I G : Type*} [Group G] {F : I → Type*} [∀ i, Group (F i)]


theorem supportedComm_fixedZero (ρ : G →* ∀ i, F i)
    (H : Subgroup G)
    (p : I) (lift : ∀ x y : F p, ∃ g : H, ρ g.val p = ⁅x,y⁆) [MulAction (F p) (Space S)]
    (f : R →+* S) (sur : Function.Surjective f)
    (full : ∀ e : Space R ≃ₗ[R] Space R,
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : F p, ∀ x, g • reducePair f x = reducePair f (e x))
    (n : ℕ) (v : Space S)
    (fixed : ∀ g ∈ Subgroup.derivedSeries H n, ρ g.val p • v = v) :
    v = 0 := by
  let π := ((Pi.evalMonoidHom F p).comp ρ).comp H.subtype
  have hr : containsBlocks π.range S := by
    apply (blocks_of_full f sur full).step
    intro x _ y _
    exact lift x y
  let _ : MulAction H (Space S) := MulAction.compHom _ π
  have hh : containsBlocks (⊤ : Subgroup H) S := by
    constructor
    · intro a b
      obtain ⟨_,⟨g,rfl⟩,hg⟩ := hr.1 a b
      exact ⟨g,Subgroup.mem_top _,hg⟩
    · intro a b
      obtain ⟨_,⟨g,rfl⟩,hg⟩ := hr.2 a b
      exact ⟨g,Subgroup.mem_top _,hg⟩
  exact hh.fixedZero n v fixed

theorem restrictAt_fixedZero (ρ : G →* ∀ i, F i)
    (image : ρ.range.index = 2) (s : Finset I) (U : ∀ i, Subgroup (F i))
    (p : I) (hp : p ∉ s) [MulAction (F p) (Space S)]
    (f : R →+* S) (sur : Function.Surjective f)
    (full : ∀ e : Space R ≃ₗ[R] Space R,
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : F p, ∀ x, g • reducePair f x = reducePair f (e x))
    (n : ℕ) (v : Space S)
    (fixed : ∀ g ∈ Subgroup.derivedSeries (restrictAt ρ s U) n, ρ g.val p • v = v) :
    v = 0 := by
  exact supportedComm_fixedZero ρ (restrictAt ρ s U) p (restrictAt_comm ρ image s U p hp)
    f sur full n v fixed

end Q473Plus.Surface
