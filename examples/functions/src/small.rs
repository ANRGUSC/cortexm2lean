//! Small functions of our own, compiled with rustc -Copt-level=s.
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
#[no_mangle]
pub extern "C" fn hex_value(c: u8) -> u8 {
    match c { b'0'..=b'9' => c - b'0', b'a'..=b'f' => c - b'a' + 10, b'A'..=b'F' => c - b'A' + 10, _ => 255 }
}
#[no_mangle]
pub extern "C" fn saturating_sub(a: u32, b: u32) -> u32 { a.saturating_sub(b) }
#[no_mangle]
pub extern "C" fn round_up8(n: u32) -> u32 { (n + 7) / 8 * 8 }
#[no_mangle]
pub extern "C" fn swap_ends(p: &mut [u8; 6]) { p.swap(0, 5) }
