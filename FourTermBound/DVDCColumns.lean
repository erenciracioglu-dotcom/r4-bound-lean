module

public import FourTermBound.DVDCShiftPair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

def line (f : G → ℝ) (s : Finset (Fin q)) (Y : Fin q → G) (x : G) :=
  ∏ j ∈ s, f (x + Y j)

def step (W f : G → ℝ) (y : G) := av (fun x => W x * f (x+y))

omit [Fintype G] in
lemma line_nonneg (hf : ∀ x, 0 ≤ f x) (s : Finset (Fin q)) (Y : Fin q → G) (x : G) :
    0 ≤ line f s Y x := prod_nonneg fun _ _ => hf _

omit [Fintype G] in
lemma line_cap (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ R)
    (s : Finset (Fin q)) (Y : Fin q → G) (x : G) : line f s Y x ≤ R^q := by
  have hh := prod_le_prod₀ (s:=s) (fun j _ => hf (x+Y j)) (fun j _ => hg (x+Y j))
  rw [prod_const] at hh
  exact hh.trans (pow_le_pow_right₀ hR ((card_le_univ _).trans_eq (Fintype.card_fin q)))

lemma replace_mean (i : Fin q) (F : (Fin q → G) → ℝ) :
    av F = av (fun Y : Fin q → G => av (fun y => F (Function.update Y i y))) := by
  let put (P : (Fin q → G) × G) := (Function.update P.1 i P.2, P.1 i)
  have hi : Function.Involutive put := by
    rintro ⟨Y,y⟩
    simp [put]
  have he := av_inj hi.injective (fun P => F P.1)
  simpa only [av_pair,put,av_const] using he.symm

lemma insert_mean (hi : i ∉ s) (f : G → ℝ) (Y : Fin q → G) (y : G) :
    av (line f (insert i s) (Function.update Y i y)) = step (line f s Y) f y := by
  apply av_congr
  intro x
  rw [line,prod_insert hi,Function.update_self,mul_comm]
  exact congrArg (· * _) (prod_congr rfl fun j hj =>
    by rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])

lemma tile_power (q : ℕ) (f : G → ℝ) :
    tile q f = av (fun Y : Fin q → G => (av (line f univ Y))^q) :=
  (columns (fun x y => f (x+y)) q).symm

end DC
end FourTerm
