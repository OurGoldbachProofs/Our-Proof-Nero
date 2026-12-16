import Mathlib

namespace Q484.Crystal
variable {L U D P Q : Type*} [Field L] [Field U] [Field D] [Algebra L U] [Algebra L D]
    [AddGroup P] [AddGroup Q]

theorem trace_order_translate (F : P → U →ₐ[L] LaurentSeries L)
    (G : Q → D →ₐ[L] LaurentSeries L)
    (σ : P → U →ₐ[L] U) (τ : Q → D →ₐ[L] D)
    (A : ∀ p q z, F p (σ q z) = F (p + q) z)
    (B : ∀ p q z, G p (τ q z) = G (p + q) z)
    (φ : P →+ Q) (pull : D →ₐ[L] U)
    (hom : ∀ p z, σ p (pull z) = pull (τ (φ p) z))
    (ord : ∀ z, (F 0 (pull z)).order = (G 0 z).order) :
    ∀ p z, (F p (pull z)).order = (G (φ p) z).order := by
  intro p z
  have s := A 0 p (pull z)
  have t := B 0 (φ p) z
  rw [zero_add,hom] at s
  rw [zero_add] at t
  rw [← s,ord,t]

theorem trace_order_from_generators (F : P → U →ₐ[L] LaurentSeries L)
    (G : Q → D →ₐ[L] LaurentSeries L)
    (σ : P → U →ₐ[L] U) (τ : Q → D →ₐ[L] D)
    (A : ∀ p q z, F p (σ q z) = F (p + q) z)
    (B : ∀ p q z, G p (τ q z) = G (p + q) z)
    (φ : P →+ Q) (pull : D →ₐ[L] U) (X Y : D)
    (ext : ∀ a b : D →ₐ[L] U, a X = b X → a Y = b Y → a = b)
    (homX : ∀ p, σ p (pull X) = pull (τ (φ p) X))
    (homY : ∀ p, σ p (pull Y) = pull (τ (φ p) Y))
    (ord : ∀ z, (F 0 (pull z)).order = (G 0 z).order) :
    ∀ p z, (F p (pull z)).order = (G (φ p) z).order := by
  refine trace_order_translate F G σ τ A B φ pull ?_ ord
  intro p z
  exact DFunLike.congr_fun (ext ((σ p).comp pull) (pull.comp (τ (φ p))) (homX p) (homY p)) z

end Q484.Crystal
