import Q473Plus.Lie.RawOps
import Q473Plus.Lie.ApproxTree
namespace Q473Plus.Lie.Greenberg.RawOps
open ApproxTree
variable {C A W D : Type} [CommRing A] [DecidableEq A]

def verify (o : RawOps C) (test : List C → C → W → Bool) (f : C)
    (F : List C) : ApproxTree C W → Bool
  | .vanish n u => o.eqB (o.run F u) (o.mul (o.nat (n+1)) f)
  | .branch a b n u l r =>
    o.eqB (o.run F u) (o.mul (o.nat (n+1)) (o.mul a b)) &&
      verify o test f (a :: F) l && verify o test f (b :: F) r
  | .chart q d l => test F q d && verify o test f (q :: F) l

def interpret (e : C → A) (p : W → D) : ApproxTree C W → ApproxTree A D
  | .vanish n u => .vanish n (expr e u)
  | .branch a b n u l r =>
    .branch (e a) (e b) n (expr e u) (interpret e p l) (interpret e p r)
  | .chart q d l => .chart (e q) (p d) (interpret e p l)

theorem cost_eq (e : C → A) (p : W → D) (u : ApproxTree C W) :
    threshold (interpret e p u) = threshold u := by
  induction u <;> simp_all only [interpret,threshold]

variable {o : RawOps C} {e : C → A} {p : W → D}
    {test : List C → C → W → Bool} {good : Finset A → A → D → Bool}

theorem verify_spec (h : o.Models e)
    (ht : ∀ F q d, test F q d = true ↔ good (inputs e F) (e q) (p d) = true)
    (f : C) (F : List C) (u : ApproxTree C W) :
    o.verify test f F u = true ↔ check good (e f) (inputs e F) (interpret e p u) = true := by
  induction u generalizing F with
  | vanish n u =>
    simp only [verify,interpret,check,h.eqB,run_spec o h,h.mul,h.nat,decide_eq_true_eq]
  | branch a b n u l r hl hr =>
    simp only [verify,interpret,check,Bool.and_eq_true,h.eqB,run_spec o h,h.mul,h.nat,
      decide_eq_true_eq,hl,hr,inputs_cons]
  | chart q d l hl =>
    simp only [verify,interpret,check,Bool.and_eq_true,ht,hl,inputs_cons]

theorem lift_verified (h : o.Models e)
    (ht : ∀ F q d, good F q d = true → ∃ w, p w = d)
    (f : A) (F : Finset A) (v : ApproxTree A D)
    (hv : check good f F v = true) : ∃ u, interpret e p u = v := by
  induction v generalizing F with
  | vanish n u =>
    obtain ⟨s,rfl⟩ := expr_onto h.onto u
    exact ⟨.vanish n s,rfl⟩
  | branch a b n u l r hl hr =>
    simp only [check,Bool.and_eq_true] at hv
    obtain ⟨x,rfl⟩ := h.onto a
    obtain ⟨y,rfl⟩ := h.onto b
    obtain ⟨s,rfl⟩ := expr_onto h.onto u
    obtain ⟨t,rfl⟩ := hl _ hv.1.2
    obtain ⟨z,rfl⟩ := hr _ hv.2
    exact ⟨.branch x y n s t z,rfl⟩
  | chart q d l hl =>
    simp only [check,Bool.and_eq_true] at hv
    obtain ⟨x,rfl⟩ := h.onto q
    obtain ⟨s,rfl⟩ := ht _ _ _ hv.1
    obtain ⟨t,rfl⟩ := hl _ hv.2
    exact ⟨.chart x s t,rfl⟩

def search [Encodable C] [Encodable W] (o : RawOps C)
    (test : List C → C → W → Bool) (f : C) (F : List C)
    (h : ∃ u, o.verify test f F u = true) :
    {u // o.verify test f F u = true} :=
  Q473Plus.Effect.certificate
    (fun n => (Encodable.decode n : Option (ApproxTree C W)).getD (.vanish 0 .zero))
    (fun u => ⟨Encodable.encode u,by simp⟩) (o.verify test f F) h

end Q473Plus.Lie.Greenberg.RawOps
