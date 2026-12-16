import Q473Plus.Effect.QuotientGraph
namespace Q473Plus.Effect.Atlas

theorem square_detects {A : Type*} [CommGroup A] {N : ℕ}
    (odd : Odd N) {x y : A} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (sq : x^2 = y^2) : x = y := by
  obtain ⟨n,hn⟩ := odd
  rw [hn, pow_succ, pow_mul, sq, ← pow_mul] at hx
  rw [hn, pow_succ] at hy
  exact mul_left_cancel (hx.trans hy.symm)

theorem cancel_polarization {A : Type*} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    {N : ℕ} (hn : 0 < N) {x y : A} (eq : (2*N) • x = (2*N) • y) : x = y := by
  apply smul_right_injective A (show ((2*N : ℕ) : ℤ) ≠ 0 by positivity)
  simpa only [natCast_zsmul] using eq

variable {P X G : Type*} [Group G] [MulAction G P]

def projected (G : Type*) [Group G] [MulAction G P]
    (family : X → P → Prop) (p : P) (x : X) : Prop :=
  ∃ q, family x q ∧ ∃ g : G, g • q = p

theorem projected_complete (family : X → P → Prop)
    (cover : ∀ p, ∃ x q, family x q ∧ ∃ g : G, g • q = p) :
    ∀ p, ∃ x, projected G family p x := cover

theorem projected_separates (family : X → P → Prop)
    (overlap : ∀ x p q, family x p → family x q → ∃ g : G, g • p = q)
    (unique : ∀ p x y, projected G family p x → projected G family p y → x = y) :
    Separates (fun p q => ∃ g : G, g • p = q) (projected G family) := by
  rintro p q x y ⟨a,ha,g,rfl⟩ ⟨b,hb,h,rfl⟩
  constructor
  · rintro rfl
    obtain ⟨u,hu⟩ := overlap x a b ha hb
    refine ⟨h * u * g⁻¹,?_⟩
    rw [mul_smul,inv_smul_smul,mul_smul,hu]
  · rintro ⟨u,hu⟩
    apply unique (h • b) x y _ ⟨b,hb,h,rfl⟩
    exact ⟨a,ha,u*g,by rw [mul_smul,hu]⟩

theorem projected_quotient (family : X → P → Prop)
    (cover : ∀ p, ∃! x, projected G family p x)
    (overlap : ∀ x p q, family x p → family x q → ∃ g : G, g • p = q)
    (full : ∀ x, ∃ p, family x p) :
    ∃ code : P → X, Function.Surjective code ∧
      (∀ p, projected G family p (code p)) ∧
      ∀ p q, code p = code q ↔ ∃ g : G, g • p = q := by
  choose code hc using fun p => (cover p).exists
  have uniq (p : P) (x y : X) (a : projected G family p x) (b : projected G family p y) :
      x = y := (cover p).unique a b
  refine ⟨code,?_,hc,fun p q => projected_separates family overlap uniq p q _ _ (hc p) (hc q)⟩
  intro x
  obtain ⟨p,hp⟩ := full x
  exact ⟨p,uniq p _ _ (hc p) ⟨p,hp,1,one_smul _ _⟩⟩

end Q473Plus.Effect.Atlas
