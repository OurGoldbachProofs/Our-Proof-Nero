import Q473Plus.Lie.TermSystem
import Q473Plus.Lie.CutIdeal
import Q473Plus.Cad.SkolemBound
namespace Q473Plus.Lie.Greenberg
open Term Q473Plus.Cad.Skolem

def SectionTheorem : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V], MoretBailly V

variable {σ : Type} [Fintype σ] [Encodable σ]

theorem refutation (mb : SectionTheorem) (F : List (SyntaxPoly σ)) :
    ¬ ∃ v, ∀ k u, Formula.eval v (system F k u) = true := by
  rintro ⟨v,hv⟩
  have all (k : ℕ) (a b c d : Term) (cs : List Term) (y : σ → Term) :
      Formula.eval v (ringClause a b c d) = true ∧ Formula.eval v (hs cs a) = true ∧
      Formula.eval v (obstruction F k y) = true := by
    simpa only [system,Formula.eval_conj] using hv k (a,b,c,d,cs,y)
  have h : TermLaws (relOf v) :=
    (ringClause_iff v).mp (fun a b c d => (all 0 a b c d [] origin).1)
  letI : HenselianLocalRing h.Model :=
    hs_model (v := v) h (fun cs x => (all 0 x x x x cs origin).2.1)
  have obs (k : ℕ) (y : σ → Term) :=
    (obstruction_iff (Reads.model h) F k y).mp (all k zero zero zero zero [] y).2.2
  have bounds : ∀ m : ℕ, 0 < m → ¬ (h.mk scale)^(m+1) ∣ (m : h.Model) := by
    rintro (_|k) hm
    · omega
    exact (obs k origin).2.2.1
  have o := obs 0 origin
  obtain ⟨y,hy,hz⟩ := section_lift (mb h.Model) o.1 o.2.1 bounds
    (Grid.poly id '' {P | P ∈ F}) (h.mk ∘ origin) (by
      rintro _ ⟨P,hP,rfl⟩ k
      exact (obs k origin).2.2.2.1 P hP)
  choose t ht using fun i => h.surj (y i)
  apply (obs 0 t).2.2.2.2
  constructor
  · intro i
    rw [ht]
    exact hy i
  · intro P hP
    rw [show h.mk ∘ t = y from funext ht]
    exact hz _ ⟨P,hP,rfl⟩

def precision (mb : SectionTheorem) (F : List (SyntaxPoly σ)) : ℕ :=
  bound (system F) (refutation mb F)

end Q473Plus.Lie.Greenberg
