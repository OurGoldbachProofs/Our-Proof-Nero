import Q473Plus.Effect.Branches

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {R I J : Type}

def Formula.relabel (f : I → J) : Formula R I → Formula R J
  | .coeff a => .coeff a
  | .var i => .var (f i)
  | .sub a b => .sub (a.relabel f) (b.relabel f)
  | .add a b => .add (a.relabel f) (b.relabel f)
  | .mul a b => .mul (a.relabel f) (b.relabel f)

def Test.relabel (f : I → J) : Test R I → Test R J
  | .zero p => .zero (p.relabel f)
  | .neg a => .neg (a.relabel f)
  | .conj a b => .conj (a.relabel f) (b.relabel f)
  | .disj a b => .disj (a.relabel f) (b.relabel f)

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem Formula.eval_relabel (f : I → J) (c : R → k) (z : J → Ω) (p : Formula R I) :
    aeval z ((p.relabel f).poly c) = aeval (z ∘ f) (p.poly c) := by
  induction p <;> simp_all [relabel, poly]

theorem Test.holds_relabel (f : I → J) (c : R → k) (z : J → Ω) (a : Test R I) :
    (a.relabel f).holds c z ↔ a.holds c (z ∘ f) := by
  induction a <;> simp_all [relabel, holds, Formula.eval_relabel]

namespace Joint

variable {P X U Y V : Type}

/-- Both relations read the same presentation. The two blocks U,V are
private witness variables, including any projective coordinate changes. -/
def graph (e : (P ⊕ ((X ⊕ U) ⊕ (Y ⊕ V))) ≃ J)
    (left : Test R (P ⊕ X ⊕ U)) (right : Test R (P ⊕ Y ⊕ V)) : Test R J :=
  .conj (left.relabel (e ∘ Sum.map id Sum.inl)) (right.relabel (e ∘ Sum.map id Sum.inr))

def source (e : (P ⊕ ((X ⊕ U) ⊕ (Y ⊕ V))) ≃ J) (i : X) : J :=
  e (.inr (.inl (.inl i)))

def target (e : (P ⊕ ((X ⊕ U) ⊕ (Y ⊕ V))) ≃ J) (i : Y) : J :=
  e (.inr (.inr (.inl i)))

def relation (test : Test R (P ⊕ X ⊕ U)) (c : R → k) (p : P → Ω) (x : X → Ω) : Prop :=
  ∃ u : U → Ω, test.holds c (Sum.elim p (Sum.elim x u))

theorem sound (e : (P ⊕ ((X ⊕ U) ⊕ (Y ⊕ V))) ≃ J)
    (left : Test R (P ⊕ X ⊕ U)) (right : Test R (P ⊕ Y ⊕ V)) (c : R → k)
    (v : J → Ω) (hv : (graph e left right).holds c v) :
    ∃ p, relation left c p (v ∘ source e) ∧ relation right c p (v ∘ target e) := by
  rw [graph, Test.holds, Test.holds_relabel, Test.holds_relabel] at hv
  refine ⟨fun i => v (e (.inl i)), ⟨fun i => v (e (.inr (.inl (.inr i)))), ?_⟩,
    ⟨fun i => v (e (.inr (.inr (.inr i)))), ?_⟩⟩
  · convert hv.1 using 1
    congr 1
    funext i
    rcases i with i | i | i <;> rfl
  · convert hv.2 using 1
    congr 1
    funext i
    rcases i with i | i | i <;> rfl

theorem total (e : (P ⊕ ((X ⊕ U) ⊕ (Y ⊕ V))) ≃ J)
    (left : Test R (P ⊕ X ⊕ U)) (right : Test R (P ⊕ Y ⊕ V)) (c : R → k)
    (a : Test R X)
    (image : ∀ x : X → Ω, a.holds c x → ∃ p, relation left c p x)
    (cover : ∀ (p : P → Ω) x, relation left c p x → ∃ y, relation right c p y)
    (x : X → Ω) (hx : a.holds c x) :
    ∃ w : J → Ω, (graph e left right).holds c w ∧ w ∘ source e = x := by
  obtain ⟨p,hp⟩ := image x hx
  obtain ⟨y,v,hv⟩ := cover p x hp
  obtain ⟨u,hu⟩ := hp
  let z := Sum.elim p (Sum.elim (Sum.elim x u) (Sum.elim y v))
  refine ⟨z ∘ e.symm, ?_, ?_⟩
  · rw [graph, Test.holds, Test.holds_relabel, Test.holds_relabel]
    constructor
    · have h : (z ∘ e.symm) ∘ (e ∘ Sum.map id Sum.inl) = Sum.elim p (Sum.elim x u) := by
        funext i
        rcases i with i | i | i <;> simp [z]
      rw [h]
      exact hu
    · have h : (z ∘ e.symm) ∘ (e ∘ Sum.map id Sum.inr) = Sum.elim p (Sum.elim y v) := by
        funext i
        rcases i with i | i | i <;> simp [z]
      rw [h]
      exact hv
  · funext i
    simp [source, z]

def pack (p n u m v : ℕ) :
    (Fin p ⊕ ((Fin n ⊕ Fin u) ⊕ (Fin m ⊕ Fin v))) ≃ Fin (p + ((n + u) + (m + v))) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

end Joint
end Q473Plus.Effect.Atlas

