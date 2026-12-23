import { defineConfig, devices } from '@playwright/test'

export default defineConfig({
  testDir: 'test',
  testMatch: '*.spec.js',
  fullyParallel: true,
  forbidOnly: !!process.env.CI,
  retries: process.env.CI ? 1 : 0,
  // Requests that a service worker makes cannot be replaced by page.route, so
  // only offline.spec.js has one.
  use: { serviceWorkers: 'block', baseURL: 'http://localhost:8123', trace: 'retain-on-failure' },
  webServer: { command: 'node scripts/serve.mjs', url: 'http://localhost:8123', reuseExistingServer: !process.env.CI },
  projects: [{ name: 'chromium', use: { ...devices['Desktop Chrome'] } }],
})
