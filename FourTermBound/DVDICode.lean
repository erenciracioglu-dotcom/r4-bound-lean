module

public import FourTermBound.DVDIInward

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

def slots (b : ℝ) := ⌈exp b⌉₊+1
abbrev Symbol (b : ℝ) := Fin (slots b)
abbrev Key (b : ℝ) (I : Box) :=
  Symbol b × (Fin I.n → Symbol b × Symbol b × Symbol b)

lemma fits_slot {a : ℕ} (h : (a:ℝ) ≤ exp b) : a < slots b :=
  Nat.lt_succ_of_le (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))

namespace Candidate
variable (R : Candidate b I)

lemma step_lt : R.V.step < slots b :=
  fits_slot (R.fits.step.trans (exp_le_exp.mpr (by linarith only [R.big])))

include R in
lemma addr {a : ℕ} (i : Fin I.n) (h : a ≤ I.H i) : a/grain b (I.H i) < slots b :=
  fits_slot ((index_le b (I.pos i) h).trans (exp_le_exp.mpr (by linarith only [R.big])))

def key : Key b I :=
  (⟨R.V.step,R.step_lt⟩,fun i =>
    (⟨(R.V.base i).toNat % R.V.step,
      (Nat.mod_lt _ R.V.positive).trans R.step_lt⟩,
    ⟨(R.V.base i).toNat / R.V.step / grain b (I.H i),
      R.addr i ((Nat.div_le_self _ _).trans (by have := R.fits.base i;omega))⟩,
    ⟨R.V.len i / grain b (I.H i),R.addr i (R.fits.len i)⟩))

def origin (c : Key b I) (i : Fin I.n) : ℤ :=
  ↑((c.2 i).1.val + c.1.val*(grain b (I.H i)*((c.2 i).2.1.val+1)))

def count (c : Key b I) (i : Fin I.n) := grain b (I.H i)*((c.2 i).2.2.val-1)

lemma base_eq : R.inner.base = origin R.key := by
  funext i
  simp only [inner,origin,key,jump,← encode_base (grain_pos b (I.pos i))]
  rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (R.fits.base i).1]

lemma len_eq : R.inner.len = count R.key := rfl

theorem same {W : Candidate b I} (h : R.key = W.key) : R.inner = W.inner := by
  have hs : R.inner.step = W.inner.step := congrArg (fun z => z.1.val) h
  have ha := R.base_eq.trans ((congrArg origin h).trans W.base_eq.symm)
  have hl := R.len_eq.trans ((congrArg count h).trans W.len_eq.symm)
  suffices ∀ U V : Progressions I.n, U.step = V.step → U.base = V.base → U.len = V.len →
      U = V from this _ _ hs ha hl
  rintro ⟨s,_,x,l,_⟩ ⟨s',_,x',l',_⟩ rfl rfl rfl
  rfl

end Candidate
end DI
end FourTerm
