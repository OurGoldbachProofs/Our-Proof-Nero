import HistorySyntax
import HistoryTable

/-! Countably many possible finite comparison tables together with spectra.
The same code supplies the actual isomorphism, not just its existence. -/
namespace E949.Restriction.Padding
open E949.Syntax949
open scoped Classical

abbrev Code := Σ n : ℕ, Table n × (Σ k : ℕ, Term k n)

theorem countable_code : Countable Code := by
  unfold Code
  infer_instance

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}

def HasSyntax (X : Frame α) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n ≃ X.coord, Generated (pull a '' X.spectrum)

def Represents (c : Code) (X : Frame α) : Prop :=
  ∃ a : Fin c.1 ≃ X.coord, table X a = c.2.1 ∧
    pull a '' X.spectrum = eval c.2.2.1 c.1 c.2.2.2

theorem hasSyntax_iff : HasSyntax X ↔ ∃ c, Represents c X := by
  constructor
  · rintro ⟨n,a,k,t,h⟩
    exact ⟨⟨n,table X a,k,t⟩,a,rfl,h.symm⟩
  · rintro ⟨c,a,_,h⟩
    exact ⟨c.1,a,c.2.2.1,c.2.2.2,h.symm⟩

theorem same_code {c : Code} (x : Represents c X) (y : Represents c Y) :
    ∃ f send, Extension (⟨X,Set.univ⟩ : State α) (⟨Y,Set.univ⟩ : State α) f send := by
  obtain ⟨a,ha,sa⟩ := x
  obtain ⟨b,hb,sb⟩ := y
  exact ⟨_,_,extension_of_table a b (ha.trans hb.symm) (sa.trans sb.symm)⟩

theorem same_condition {c : Code} (x : Represents c X) (y : Represents c Y) :
    Condition Move Good (⟨X,Set.univ⟩ : State α) ↔
    Condition Move Good (⟨Y,Set.univ⟩ : State α) := by
  obtain ⟨_,_,e⟩ := same_code x y
  exact e.condition_iff_of_full rfl

theorem repeat_code {I : Type*} (large : ¬ Countable I) (family : I → Frame α)
    (syntaxOf : ∀ i, HasSyntax (family i)) :
    ∃ i j, i ≠ j ∧ ∃ c, Represents c (family i) ∧ Represents c (family j) := by
  have codes : ∀ i, ∃ c, Represents c (family i) := fun i => hasSyntax_iff.mp (syntaxOf i)
  choose label hl using codes
  by_contra none
  have inj : Function.Injective label := by
    intro i j eq
    by_contra neq
    exact none ⟨i,j,neq,label i,hl i,eq.symm ▸ hl j⟩
  haveI : Countable Code := countable_code
  exact large inj.countable

#print axioms countable_code
#print axioms same_condition
#print axioms repeat_code
end E949.Restriction.Padding
