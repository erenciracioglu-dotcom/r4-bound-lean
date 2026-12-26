module

public import FourTermBound.DVMixedGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}

namespace SliceData
variable (R : SliceData b I)

def encode (b : ℝ) (H a : ℕ) := if 3*b ≤ log H then a / grain b H else a

lemma step_lt : R.V.step < slots (3*b) :=
  fits_slot (R.fits.step.trans (exp_le_exp.mpr (by linarith only [R.big])))

include R in
lemma addr {a : ℕ} (i : Fin I.n) (h : a ≤ I.H i) : encode b (I.H i) a < slots (3*b) := by
  rw [encode]
  split
  next => exact fits_slot ((index_le b (I.pos i) h).trans (exp_le_exp.mpr (by linarith only [R.big])))
  next hl =>
    have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    exact fits_slot ((Nat.cast_le.mpr h).trans ((log_lt_iff_lt_exp hp).mp (lt_of_not_ge hl)).le)

def key : Key (3*b) I :=
  (⟨R.V.step,R.step_lt⟩,fun i =>
    (⟨(R.V.base i).toNat % R.V.step,
      (Nat.mod_lt _ R.V.positive).trans R.step_lt⟩,
    ⟨encode b (I.H i) ((R.V.base i).toNat / R.V.step),
      R.addr i ((Nat.div_le_self _ _).trans (by have := R.fits.base i;omega))⟩,
    ⟨encode b (I.H i) (R.V.len i),R.addr i (R.fits.len i)⟩))

def origin (c : Key (3*b) I) (i : Fin I.n) : ℤ :=
  ↑((c.2 i).1.val + c.1.val*(if 3*b ≤ log (I.H i) then
    grain b (I.H i)*((c.2 i).2.1.val+1) else (c.2 i).2.1.val))

def count (c : Key (3*b) I) (i : Fin I.n) :=
  if 3*b ≤ log (I.H i) then grain b (I.H i)*((c.2 i).2.2.val-1) else (c.2 i).2.2.val

lemma base_eq : R.inner.base = origin R.key := by
  funext i
  simp only [inner,origin,key,jump,encode]
  split
  next =>
    simp only [← encode_base (grain_pos b (I.pos i))]
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (R.fits.base i).1]
  next =>
    simp only [Nat.mod_add_div,Int.toNat_of_nonneg (R.fits.base i).1,
      Nat.cast_zero,mul_zero,add_zero]

lemma len_eq : R.inner.len = count R.key := by
  funext i
  by_cases h : 3*b ≤ log (I.H i) <;> simp [inner,length,count,key,encode,h,trim,blocks]

theorem same {W : SliceData b I} (h : R.key = W.key) : R.inner = W.inner := by
  have hs : R.inner.step = W.inner.step := congrArg (fun z => z.1.val) h
  have ha := R.base_eq.trans ((congrArg origin h).trans W.base_eq.symm)
  have hl := R.len_eq.trans ((congrArg count h).trans W.len_eq.symm)
  suffices ∀ U V : Progressions I.n, U.step = V.step → U.base = V.base → U.len = V.len →
      U = V from this _ _ hs ha hl
  rintro ⟨s,_,x,l,_⟩ ⟨s',_,x',l',_⟩ rfl rfl rfl
  rfl

end SliceData
end DP
end FourTerm
