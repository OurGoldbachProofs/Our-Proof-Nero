import Q473Plus.Effect.Formula

namespace Q473Plus.Effect.Atlas
open MvPolynomial

inductive Test (R ι : Type) where
  | zero (p : Formula R ι)
  | neg (a : Test R ι)
  | conj (a b : Test R ι)
  | disj (a b : Test R ι)

inductive Tree (R ι : Type) where
  | yes
  | no
  | split (p : Formula R ι) (zero nonzero : Tree R ι)

structure Basic (R ι : Type) where
  equations : List (Formula R ι)
  invert : Formula R ι

variable {R ι : Type}

def Test.compile : Test R ι → Tree R ι → Tree R ι → Tree R ι
  | .zero p, t, f => .split p t f
  | .neg a, t, f => a.compile f t
  | .conj a b, t, f => a.compile (b.compile t f) f
  | .disj a b, t, f => a.compile t (b.compile t f)

def Basic.onZero (b : Basic R ι) (p : Formula R ι) : Basic R ι :=
  ⟨p :: b.equations, b.invert⟩

def Basic.onNonzero (b : Basic R ι) (p : Formula R ι) : Basic R ι :=
  ⟨b.equations, .mul p b.invert⟩

def Tree.leaves : Tree R ι → Basic R ι → List (Basic R ι)
  | .yes, b => [b]
  | .no, _ => []
  | .split p t f, b => t.leaves (b.onZero p) ++ f.leaves (b.onNonzero p)

def Test.charts (a : Test R ι) (one : R) : List (Basic R ι) :=
  (a.compile .yes .no).leaves ⟨[], .coeff one⟩

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (c : R → F) (x : ι → Ω)

def Test.holds : Test R ι → Prop
  | .zero p => aeval x (p.poly c) = 0
  | .neg a => ¬ a.holds
  | .conj a b => a.holds ∧ b.holds
  | .disj a b => a.holds ∨ b.holds

def Tree.holds : Tree R ι → Prop
  | .yes => True
  | .no => False
  | .split p t f => (aeval x (p.poly c) = 0 ∧ t.holds) ∨
      (aeval x (p.poly c) ≠ 0 ∧ f.holds)

def Basic.holds (b : Basic R ι) : Prop :=
  (∀ p ∈ b.equations, aeval x (p.poly c) = 0) ∧ aeval x (b.invert.poly c) ≠ 0

theorem Test.compile_spec (a : Test R ι) (t f : Tree R ι) :
    (a.compile t f).holds c x ↔
    (a.holds c x ∧ t.holds c x) ∨ (¬a.holds c x ∧ f.holds c x) := by
  induction a generalizing t f with
  | zero => rfl
  | neg a ih => rw [compile, ih, holds]; tauto
  | conj a b ha hb => rw [compile, ha, hb, holds]; tauto
  | disj a b ha hb => rw [compile, ha, hb, holds]; tauto

theorem Tree.leaves_spec (a : Tree R ι) (b : Basic R ι) :
    (∃ d ∈ a.leaves b, d.holds c x) ↔ b.holds c x ∧ a.holds c x := by
  induction a generalizing b with
  | yes => simp [leaves, holds]
  | no => simp [leaves, holds]
  | split p t f ht hf =>
    rw [leaves]
    simp only [List.mem_append, or_and_right, exists_or, ht, hf]
    rw [holds]
    simp only [Basic.holds, Basic.onZero, Basic.onNonzero, List.forall_mem_cons,
      Formula.poly, map_mul, mul_ne_zero_iff]
    tauto

theorem Test.charts_spec (a : Test R ι) (one : R) (hone : c one = 1) :
    (∃ b ∈ a.charts one, b.holds c x) ↔ a.holds c x := by
  rw [charts, Tree.leaves_spec, compile_spec]
  simp [Basic.holds, Formula.poly, hone, Tree.holds]

end Q473Plus.Effect.Atlas

