import GapsFacDom
import GapsFacSelect
import GapsFacAsymp
open Finset Filter
open scoped Classical
namespace Gaps.Fac
variable {K k M L : ℕ}

theorem order_of_embedding (g : Fin k → ℕ) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin k), HasOrder g π := by
  let s := univ.image g
  have hc : s.card = k := by simp [s,card_image_of_injective _ hg]
  let r : Fin k → ↥s := fun i => ⟨g i,mem_image_of_mem _ (mem_univ i)⟩
  have hr : Function.Bijective r := by
    refine ⟨fun i j h => hg (congrArg Subtype.val h),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  refine ⟨(Equiv.ofBijective r hr).trans (s.orderIsoOfFin hc).symm.toEquiv,?_⟩
  intro i j
  exact ((s.orderIsoOfFin hc).symm.lt_iff_lt (x := r i) (y := r j)).symm

theorem witness (hk : 0 < k) (hm : k ≤ M) (hK : K = M*2^L)
    (mom : FixedMoments k K) (σ : Equiv.Perm (Fin (K-1))) :
    ∃ (r : Fin k → Fin (K-1)) (π : Equiv.Perm (Fin k)), StrictMono r ∧
      (∑ i, level L (r i)) ≤ 512*k ∧ Fixed k π ∧
      ∀ i j, level L (r i) = level L (r j) → (σ (r i) < σ (r j) ↔ π i < π j) := by
  obtain ⟨e,he,cmp⟩ := exponents (level L) σ
  let H := Fixed.shifts 2 K.factorial e
  have dom : Fixed.Dominates 1 e H :=
    Fixed.shifts_dominate_le le_rfl (by norm_num) (Nat.factorial_pos _) he
  have adm : Admissible H := by
    apply admissible_of_dvd
    intro p hp le i
    exact dvd_trans (Nat.dvd_factorial hp.pos le) (Fixed.shifts_dvd i)
  obtain ⟨I,mono,cost,recurs⟩ := select_run hk hm hK mom dom.mono adm
  obtain ⟨r,hr,lev,order⟩ := dominant L σ I mono he cmp dom
  have inj : Function.Injective (fun i => e (liftBoundary (r i))) := by
    intro i j h
    exact hr.injective (Fin.ext (congrArg (fun a : Fin K => a.val) (he h)))
  obtain ⟨π,hπ⟩ := order_of_embedding _ inj
  refine ⟨r,π,hr,?_,⟨_,fun i j => (order i j).trans (hπ i j),recurs⟩,?_⟩
  · simp_rw [lev]
    exact cost
  · intro i j eq
    rw [← hπ i j,cmp]
    simp [eq]

#print axioms witness
end Gaps.Fac
