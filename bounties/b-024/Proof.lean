import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hRange :
      s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    simp only [RegionTable.containsWritable, List.any_eq_true] at writable
    obtain ⟨r, hr, hrr⟩ := writable
    simp only [RegionTable.containsRange, List.any_eq_true]
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hrr ⊢
    exact ⟨hrr.1.1, hrr.2⟩
  have hread :
      readByWidth
          (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w)
          (effectiveAddr (s.regs.get dst) off) w =
        s.regs.get src % 2 ^ (w.bytes * 8) := by
    cases w with
    | byte =>
      show readU8 (writeU8 s.mem _ (s.regs.get src % 2 ^ (1 * 8))) _ =
        s.regs.get src % 2 ^ (1 * 8)
      exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
    | half =>
      show readU16 (writeU16 s.mem _ (s.regs.get src % 2 ^ (2 * 8))) _ =
        s.regs.get src % 2 ^ (2 * 8)
      have hlt : s.regs.get src % 2 ^ (2 * 8) < 2 ^ 16 :=
        Nat.mod_lt _ (by decide)
      unfold readU16
      show (writeU16 s.mem _ _).read _ % 256 +
          (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    | word =>
      show readU32 (writeU32 s.mem _ (s.regs.get src % 2 ^ (4 * 8))) _ =
        s.regs.get src % 2 ^ (4 * 8)
      exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
    | dword =>
      show readU64 (writeU64 s.mem _ (s.regs.get src % 2 ^ (8 * 8))) _ =
        s.regs.get src % 2 ^ (8 * 8)
      exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step]
    rw [if_pos writable]
  rw [hstx]
  simp only [step]
  rw [sameAddr, if_pos hRange]
  show (s.regs.set dst' _).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hread
