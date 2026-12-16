import Q473Plus.Lie.Expression
import Q473Plus.Effect.Search
namespace Q473Plus.Lie.Greenberg

inductive ApproxTree (A D : Type) where
  | vanish (n : ℕ) (u : Expression A)
  | branch (a b : A) (n : ℕ) (u : Expression A) (left right : ApproxTree A D)
  | chart (q : A) (data : D) (closed : ApproxTree A D)
  deriving Encodable

namespace ApproxTree
variable {A D : Type}

def threshold : ApproxTree A D → ℕ
  | vanish n _ => n+3
  | branch _ _ n _ l r => 2 * max (threshold l) (threshold r) + (n+2)
  | chart _ _ l => 12 * threshold l

theorem positive (u : ApproxTree A D) : 0 < threshold u := by
  induction u <;> rw [threshold] <;> omega

variable [CommRing A] [DecidableEq A] (test : Finset A → A → D → Bool) (f : A)

def check (F : Finset A) : ApproxTree A D → Bool
  | vanish n u => decide (u.value F = ((n+1 : ℕ) : A)*f)
  | branch a b n u l r => decide (u.value F = ((n+1 : ℕ) : A)*(a*b)) &&
      check (insert a F) l && check (insert b F) r
  | chart q d l => test F q d && check (insert q F) l

theorem exists_tree {B : Type*} [CommRing B] [IsNoetherianRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B]
    (hm : ∀ a ∈ M, ∃ n : ℕ, 0 < n ∧ a = n)
    (base : Finset A) (gen : ∀ F : Finset A, base ⊆ F → (rational (algebraMap A B) F).IsPrime →
      algebraMap A B f ∉ rational (algebraMap A B) F →
      ∃ q d, algebraMap A B q ∉ rational (algebraMap A B) F ∧ test F q d = true)
    : ∃ u, check test f base u = true := by
  let P := fun H : Set A => ∀ G : Finset A, (G : Set A) = H → base ⊆ G → ∃ u, check test f G u = true
  have endCase (G : Finset A) (h : algebraMap A B f ∈ rational (algebraMap A B) G) :
      ∃ u, check test f G u = true := by
    obtain ⟨n,u,hu⟩ := Expression.clear G M hm h
    exact ⟨vanish n u,by simp [check,hu]⟩
  refine by_adjoining (algebraMap A B) (clear_chart M) P ?_ ?_ ?_ base base.finite_toSet base rfl (Finset.Subset.refl _)
  · rintro _ _ h G rfl hb
    exact endCase G (by rw [h]; trivial)
  · rintro _ _ hp ih G rfl hb
    by_cases h : algebraMap A B f ∈ rational (algebraMap A B) G
    · exact endCase G h
    obtain ⟨q,d,hq,hd⟩ := gen G hb hp h
    obtain ⟨l,hl⟩ := ih q hq (insert q G) (Finset.coe_insert _ _) (hb.trans (Finset.subset_insert _ _))
    exact ⟨chart q d l,by simp [check,hd,hl]⟩
  · rintro _ _ a b hab ih jh G rfl hb
    obtain ⟨n,u,hu⟩ := Expression.clear G M hm hab
    obtain ⟨l,hl⟩ := ih (insert a G) (Finset.coe_insert _ _) (hb.trans (Finset.subset_insert _ _))
    obtain ⟨r,hr⟩ := jh (insert b G) (Finset.coe_insert _ _) (hb.trans (Finset.subset_insert _ _))
    exact ⟨branch a b n u l r,by simp [check,hu,hl,hr]⟩

def find [Encodable A] [Encodable D] (F : Finset A)
    (h : ∃ u, check test f F u = true) : {u // check test f F u = true} :=
  Q473Plus.Effect.certificate
    (fun n => (Encodable.decode n : Option (ApproxTree A D)).getD (vanish 0 .zero))
    (fun u => ⟨Encodable.encode u,by simp⟩) (check test f F) h

end ApproxTree
end Q473Plus.Lie.Greenberg

