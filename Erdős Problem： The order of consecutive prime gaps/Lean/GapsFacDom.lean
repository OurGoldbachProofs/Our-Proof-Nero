import GapsFixedPower
import GapsFacLevels
import GapsFacPerm
namespace Gaps.Fac
open Finset
theorem dominant {K k : ℕ} (L : ℕ) (σ : Equiv.Perm (Fin (K-1)))
    (I : Fin (k+1) → Fin K) (mono : StrictMono I) {e H : Fin K → ℕ}
    (p : Function.Injective e) (cmp : ∀ b c : Fin (K-1),
      e (liftBoundary b) < e (liftBoundary c) ↔ level L c < level L b ∨
        (level L b = level L c ∧ σ b < σ c)) (hd : Gaps.Fixed.Dominates 1 e H) :
    ∃ f : Fin k → Fin (K-1), StrictMono f ∧
      (∀ i, level L (f i) = pairCost L (I i.castSucc) (I i.succ)) ∧ ∀ i j,
      (H (I i.succ) - H (I i.castSucc) < H (I j.succ) - H (I j.castSucc)) ↔
        e (liftBoundary (f i)) < e (liftBoundary (f j)) := by
  have lt (i : Fin k) := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have sel (i : Fin k) : ∃ b : Fin (K-1),
      I i.castSucc ≤ liftBoundary b ∧ liftBoundary b < I i.succ ∧
      ∀ x, I i.castSucc ≤ x → x < I i.succ → e x ≤ e (liftBoundary b) := by
    obtain ⟨x,hx,mx⟩ := exists_max_image (Ico (I i.castSucc) (I i.succ)) e
      ⟨I i.castSucc,mem_Ico.mpr ⟨le_rfl,lt i⟩⟩
    obtain ⟨a,b⟩ := mem_Ico.mp hx
    exact ⟨⟨x.val,by omega⟩,a,b,fun y hy hy' => mx y (mem_Ico.mpr ⟨hy,hy'⟩)⟩
  choose f lo hi mx using sel
  have inc : StrictMono f := by
    intro i j hij
    have u := mono.monotone (show i.succ ≤ j.castSucc from show i.val + 1 ≤ j.val from hij)
    exact show (liftBoundary (f i)).val < (liftBoundary (f j)).val from lt_of_lt_of_le (hi i) (u.trans (lo j))
  refine ⟨f,inc,?_,?_⟩
  · intro i
    apply dominant_eq (show (I i.castSucc).val ≤ (f i).val from lo i)
      (show (f i).val < (I i.succ).val from hi i)
    intro c a b
    by_contra! h
    exact (not_lt_of_ge (mx i (liftBoundary c) a b)) ((cmp _ _).mpr (.inl h))
  have imp (i j : Fin k) (h : e (liftBoundary (f i)) < e (liftBoundary (f j))) :
      H (I i.succ) - H (I i.castSucc) < H (I j.succ) - H (I j.castSucc) := by
    have x := hd.larger _ _ _ _ _ (lt i) (lo j) (hi j)
      (fun x a b => lt_of_le_of_lt (mx i x a b) h)
    rw [one_mul] at x
    exact_mod_cast x
  intro i j
  refine ⟨fun h => ?_,imp i j⟩
  rcases lt_trichotomy (e (liftBoundary (f i))) (e (liftBoundary (f j))) with l|eq|g
  · exact l
  · have eq' : f i = f j := Fin.ext (congrArg (fun z : Fin K => z.val) (p eq))
    obtain rfl := inc.injective eq'
    exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (imp j i g).le h).elim
#print axioms dominant
end Gaps.Fac
