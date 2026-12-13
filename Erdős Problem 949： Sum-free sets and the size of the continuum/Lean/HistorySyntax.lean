import LemmaOne

/-! The countable spectrum grammar of R001 §2. Depth and dimension are
separate, so affine images can change dimension at every constructor. -/
namespace E949.Syntax949

abbrev Space (n : ℕ) := Fin n → ℚ
abbrev Aff (n m : ℕ) := (Space n →ₗ[ℚ] Space m) × Space m

def affine {n m : ℕ} (a : Aff n m) (x : Space n) := a.1 x + a.2

theorem countable_maps (n m : ℕ) : Countable (Space n →ₗ[ℚ] Space m) := by
  let basis := Pi.basisFun ℚ (Fin n)
  let test : (Space n →ₗ[ℚ] Space m) → Fin n → Space m := fun L i => L (basis i)
  have inj : Function.Injective test := by
    intro L M eq
    exact basis.ext (fun i => congrFun eq i)
  exact inj.countable

def Term : ℕ → ℕ → Type
  | 0, n => Finset (Space n) ⊕ Unit
  | k+1, n =>
      Term k n ⊕
      (Term k n × Term k n) ⊕
      (Term k n × Term k n) ⊕
      Term k n ⊕
      (Σ m : ℕ, Term k m × Aff m n) ⊕
      (Σ m : ℕ, Term k m × Aff n m)

instance countableTerm (k n : ℕ) : Countable (Term k n) := by
  induction k generalizing n with
  | zero => rw [Term]; infer_instance
  | succ k ih =>
    letI : ∀ m, Countable (Term k m) := ih
    letI : ∀ i j, Countable (Space i →ₗ[ℚ] Space j) := countable_maps
    rw [Term]
    infer_instance

def eval : ∀ k n, Term k n → Set (Space n)
  | 0, _ => Sum.elim (fun s => ↑s) (fun _ => Set.univ)
  | k+1, n =>
    Sum.elim (eval k n) <|
    Sum.elim (fun t => eval k n t.1 ∪ eval k n t.2) <|
    Sum.elim (fun t => eval k n t.1 ∩ eval k n t.2) <|
    Sum.elim (fun t => dyHull (eval k n t)) <|
    Sum.elim (fun t => affine t.2.2 '' eval k t.1 t.2.1)
             (fun t => affine t.2.2 ⁻¹' eval k t.1 t.2.1)

def Generated {n : ℕ} (S : Set (Space n)) : Prop :=
  ∃ k, ∃ t : Term k n, eval k n t = S

theorem countable_generated (n : ℕ) : Set.Countable {S : Set (Space n) | Generated S} := by
  let decode : (Σ k : ℕ, Term k n) → Set (Space n) := fun t => eval t.1 n t.2
  apply (Set.countable_range decode).mono
  rintro S ⟨k,t,rfl⟩
  exact ⟨⟨k,t⟩,rfl⟩

variable {n m : ℕ} {S T : Set (Space n)}

theorem pad {k l : ℕ} (le : k ≤ l) (t : Term k n) :
    ∃ u : Term l n, eval l n u = eval k n t := by
  induction le with
  | refl => exact ⟨t,rfl⟩
  | step _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨Sum.inl u,hu⟩

theorem finite (s : Finset (Space n)) : Generated (↑s : Set (Space n)) :=
  ⟨0,Sum.inl s,rfl⟩

theorem univ (n : ℕ) : Generated (Set.univ : Set (Space n)) :=
  ⟨0,Sum.inr (),rfl⟩

theorem Generated.pair (s : Generated S) (t : Generated T) :
    ∃ k, ∃ a b : Term k n, eval k n a = S ∧ eval k n b = T := by
  obtain ⟨i,a,rfl⟩ := s
  obtain ⟨j,b,rfl⟩ := t
  obtain ⟨a',ha⟩ := pad (le_max_left i j) a
  obtain ⟨b',hb⟩ := pad (le_max_right i j) b
  exact ⟨max i j,a',b',ha,hb⟩

theorem Generated.union (s : Generated S) (t : Generated T) : Generated (S ∪ T) := by
  obtain ⟨k,a,b,rfl,rfl⟩ := s.pair t
  exact ⟨k+1,Sum.inr (Sum.inl (a,b)),rfl⟩

theorem Generated.inter (s : Generated S) (t : Generated T) : Generated (S ∩ T) := by
  obtain ⟨k,a,b,rfl,rfl⟩ := s.pair t
  exact ⟨k+1,Sum.inr (Sum.inr (Sum.inl (a,b))),rfl⟩

theorem Generated.hull (s : Generated S) : Generated (dyHull S) := by
  obtain ⟨k,a,rfl⟩ := s
  exact ⟨k+1,Sum.inr (Sum.inr (Sum.inr (Sum.inl a))),rfl⟩

theorem Generated.image (s : Generated S) (A : Aff n m) :
    Generated (affine A '' S) := by
  obtain ⟨k,a,rfl⟩ := s
  exact ⟨k+1,Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨n,a,A⟩)))),rfl⟩

theorem Generated.preimage (s : Generated S) (A : Aff m n) :
    Generated (affine A ⁻¹' S) := by
  obtain ⟨k,a,rfl⟩ := s
  exact ⟨k+1,Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨n,a,A⟩)))),rfl⟩

#print axioms countable_generated
#print axioms Generated.union
#print axioms Generated.image
end E949.Syntax949
