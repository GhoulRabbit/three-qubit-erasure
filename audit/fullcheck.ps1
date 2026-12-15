# Run after independent.py in this directory. Tested on PowerShell 7.6 / .NET 10.
$ErrorActionPreference='Stop'
$Source=Join-Path $PSScriptRoot 'FullAudit.cs'
$Tables=Join-Path $PSScriptRoot 'tables.bin'
Add-Type -Path $Source -CompilerOptions @('/optimize+','/checked+')
[FullAudit]::Check($Tables)

